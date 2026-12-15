module

public import RankSchmidt
public import RankSuppression
public import BasisTransfer
public import Mathlib.Analysis.Matrix.PosDef

@[expose] public section

namespace SingleCopyGisin
open scoped BigOperators Matrix ComplexOrder
open HighRank
variable {n : ℕ} {d : Fin n → ℕ}

noncomputable def onlyLocalBasis (i : Fin n) (V : Basis (d i)) (j : Fin n) : Basis (d j) :=
  if h : j = i then h.symm ▸ V else computationalBasis (d j)

@[simp] theorem onlyLocalBasis_self (i : Fin n) (V : Basis (d i)) :
    onlyLocalBasis i V i = V := by simp [onlyLocalBasis]

theorem onlyLocalBasis_other (i : Fin n) (V : Basis (d i)) (j : Apart i) :
    onlyLocalBasis i V j.val = computationalBasis (d j.val) := by
  simp [onlyLocalBasis,j.property]

theorem oneCoordinate_amp (ψ : PureState d) (i : Fin n) (V : Basis (d i)) (a : Fin (d i))
    (b : RWord d i) :
    (toLocalCoordinates (onlyLocalBasis i V) ψ).amp (joinAt (D := fun j => Fin (d j)) i a b) =
      rankContract ψ i (fun j => star (V.coef j a)) b := by
  classical
  change (∑ z : Word d, (∏ j, star ((onlyLocalBasis i V j).coef (z j)
    (joinAt (D := fun j => Fin (d j)) i a b j))) * ψ.amp z) = _
  rw [bornAmplitude_contract ψ i (onlyLocalBasis i V) (joinAt i a b)]
  have hA : joinAt (D := fun j => Fin (d j)) i a b i = a := joinAt_self (D := fun j => Fin (d j)) i a b
  have hB (j : Apart i) : joinAt (D := fun j => Fin (d j)) i a b j.val = b j :=
    joinAt_other (D := fun j => Fin (d j)) i a b j
  simp only [hA,hB,onlyLocalBasis_self,onlyLocalBasis_other]
  rw [Finset.sum_eq_single b]
  · simp [computationalBasis,unitCoord]
  · intro y _ hy
    have hN : ∃ j, y j ≠ b j := by
      by_contra! hh
      exact hy (funext hh)
    obtain ⟨j,hj⟩ := hN
    rw [Finset.prod_eq_zero (Finset.mem_univ j)
      (by simp [computationalBasis,unitCoord,hj]),zero_mul]
  · simp

noncomputable def gramMatrix (ψ : PureState d) (i : Fin n) : Matrix (Fin (d i)) (Fin (d i)) ℂ :=
  onePartyGram ψ i

theorem gramMatrix_possemidef (ψ : PureState d) (i : Fin n) :
    (gramMatrix ψ i).PosSemidef := by
  let M : Matrix (RWord d i) (Fin (d i)) ℂ := fun z j => ψ.amp (joinAt i j z)
  exact Matrix.posSemidef_conjTranspose_mul_self M

noncomputable def conjugateBasis {k : ℕ} (V : Basis k) : Basis k where
  coef j b := star (V.coef j b)
  inner a b := by
    change (∑ z : Fin k, star (star (V.coef z a)) * star (V.coef z b)) = _
    rw [show (∑ z : Fin k, star (star (V.coef z a)) * star (V.coef z b)) =
      star (∑ z : Fin k, star (V.coef z a) * V.coef z b) by simp [star_sum,star_mul,mul_comm]]
    rw [V.inner]
    split <;> simp

noncomputable def gramPhysicalBasis (ψ : PureState d) (i : Fin n) : Basis (d i) :=
  conjugateBasis (basisOfOrthonormal (gramMatrix_possemidef ψ i).isHermitian.eigenvectorBasis)

noncomputable def gramEigenvalues (ψ : PureState d) (i : Fin n) : Fin (d i) → ℝ :=
  (gramMatrix_possemidef ψ i).isHermitian.eigenvalues

theorem gramEigenvalues_nonneg (ψ : PureState d) (i : Fin n) (j : Fin (d i)) :
    0 ≤ gramEigenvalues ψ i j := (gramMatrix_possemidef ψ i).eigenvalues_nonneg j

theorem gram_local_schmidt (ψ : PureState d) (i : Fin n) (a b : Fin (d i)) :
    onePartyGram (toLocalCoordinates (onlyLocalBasis i (gramPhysicalBasis ψ i)) ψ) i a b =
      if a = b then (gramEigenvalues ψ i a : ℂ) else 0 := by
  let A := gramMatrix ψ i
  let hA := (gramMatrix_possemidef ψ i).isHermitian
  let U := (hA.eigenvectorUnitary : Matrix (Fin (d i)) (Fin (d i)) ℂ)
  have hV (j b : Fin (d i)) : (gramPhysicalBasis ψ i).coef j b = star (U j b) := rfl
  unfold onePartyGram
  simp_rw [oneCoordinate_amp,hV,star_star]
  rw [rankContract_inner_eq_gram]
  calc
    _ = (Uᴴ * A * U) a b := by
      simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      change star (U k a) * U j b * (A k j) = star (U k a) * A k j * U j b
      ring
    _ = _ := by
      have hdiag := hA.conjStarAlgAut_star_eigenvectorUnitary
      rw [Unitary.conjStarAlgAut_star_apply] at hdiag
      have H := congrFun (congrFun hdiag a) b
      change (Uᴴ * A * U) a b = _ at H
      simpa [Matrix.diagonal_apply,gramEigenvalues,hA] using! H

theorem gram_rank_three_has_three_positive (ψ : PureState d) (i : Fin n)
    (h : 3 ≤ (gramMatrix ψ i).rank) :
    ∃ a b c : Fin (d i), a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      0 < gramEigenvalues ψ i a ∧ 0 < gramEigenvalues ψ i b ∧ 0 < gramEigenvalues ψ i c := by
  classical
  let hA := (gramMatrix_possemidef ψ i).isHermitian
  rw [hA.rank_eq_card_non_zero_eigs] at h
  have hk : 2 < Fintype.card {j // gramEigenvalues ψ i j ≠ 0} := by exact h
  obtain ⟨a,b,c,hab,hac,hbc⟩ := Fintype.two_lt_card_iff.mp hk
  refine ⟨a,b,c,fun H => hab (Subtype.ext H),fun H => hac (Subtype.ext H),
    fun H => hbc (Subtype.ext H),?_,?_,?_⟩
  all_goals first |
    exact lt_of_le_of_ne (gramEigenvalues_nonneg ψ i _) a.property.symm |
    exact lt_of_le_of_ne (gramEigenvalues_nonneg ψ i _) b.property.symm |
    exact lt_of_le_of_ne (gramEigenvalues_nonneg ψ i _) c.property.symm

theorem original_state_from_high_rank_frame (ψ : PureState d) (hψ : Genuine ψ)
    (i : Fin n) (hr : 3 ≤ (gramMatrix ψ i).rank)
    (solve : ∀ (φ : PureState d) (p : Fin (d i) → ℝ), Genuine φ →
      (∀ a b, onePartyGram φ i a b = if a = b then (p a : ℂ) else 0) →
      (∀ a, 0 ≤ p a) →
      (∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ 0 < p a ∧ 0 < p b ∧ 0 < p c) →
      HasFiniteNS2Witness φ) : HasFiniteNS2Witness ψ := by
  let V := onlyLocalBasis i (gramPhysicalBasis ψ i)
  let φ := toLocalCoordinates V ψ
  have hg : Genuine φ := genuine_of_compression ψ φ (fun i => (V i).coef)
    (fromLocalCoordinates V ψ) hψ
  exact witness_of_local_coordinates V ψ (solve φ (gramEigenvalues ψ i) hg
    (gram_local_schmidt ψ i) (gramEigenvalues_nonneg ψ i)
    (gram_rank_three_has_three_positive ψ i hr))

end SingleCopyGisin
#print axioms SingleCopyGisin.gram_local_schmidt

#print axioms SingleCopyGisin.gram_rank_three_has_three_positive

#print axioms SingleCopyGisin.original_state_from_high_rank_frame
