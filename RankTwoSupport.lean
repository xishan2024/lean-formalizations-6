module

public import RankSpectral
public import RankEq7Cost
public import RankEq7Embed

@[expose] public section

namespace SingleCopyGisin
open scoped BigOperators Matrix ComplexOrder
open HighRank
variable {n : ℕ} {d : Fin n → ℕ}

theorem pure_word_nonempty (ψ : PureState d) : Nonempty (Word d) := by
  classical
  by_contra h
  haveI : IsEmpty (Word d) := not_nonempty_iff.mp h
  have H := ψ.norm_one
  simpa using H

theorem genuine_local_dimension (ψ : PureState d) (hψ : Genuine ψ) (hn : 2 ≤ n) (i : Fin n) :
    2 ≤ d i := by
  classical
  obtain ⟨z₀⟩ := pure_word_nonempty ψ
  by_contra! hi
  have hiEq (a b : Fin (d i)) : a = b := by
    apply Fin.ext
    omega
  let S : Finset (Fin n) := {i}
  let j : Fin n := if i.val = 0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
  have hj : j ≠ i := by
    intro h
    by_cases h0 : i.val = 0 <;> have H := congrArg Fin.val h <;> simp [j,h0] at H
    exact h0 H.symm
  have hS : S ≠ Finset.univ := by
    intro h
    exact hj (Finset.mem_singleton.mp (show j ∈ S from h ▸ Finset.mem_univ j))
  apply hψ S (Finset.singleton_nonempty _) hS
  refine ⟨fun _ => 1, fun v => ψ.amp (joinAt (D := fun j => Fin (d j)) i (z₀ i)
      (fun k => v ⟨k.val,Finset.mem_compl.mpr (fun H => k.property (Finset.mem_singleton.mp H))⟩)),?_⟩
  intro z
  rw [one_mul]
  congr 1
  funext k
  by_cases hk : k = i
  · subst k
    simp only [joinAt_self]
    exact hiEq _ _
  · exact (joinAt_other (D := fun j => Fin (d j)) i (z₀ i) (fun l => z l.val) ⟨k,hk⟩).symm

theorem rank_two_support_indices (ψ : PureState d) (i : Fin n)
    (hd : 2 ≤ d i) (hr : (gramMatrix ψ i).rank ≤ 2) :
    ∃ a b : Fin (d i), a ≠ b ∧ ∀ j, j ≠ a → j ≠ b → gramEigenvalues ψ i j = 0 := by
  classical
  let S := Finset.univ.filter (fun j : Fin (d i) => gramEigenvalues ψ i j ≠ 0)
  let hA := (gramMatrix_possemidef ψ i).isHermitian
  rw [hA.rank_eq_card_non_zero_eigs] at hr
  have hS : S.card ≤ 2 := by
    have hcard : S.card = Fintype.card {j : Fin (d i) // gramEigenvalues ψ i j ≠ 0} := by
      exact (Fintype.card_subtype (fun j : Fin (d i) => gramEigenvalues ψ i j ≠ 0)).symm
    simpa only [hcard] using! hr
  have hd' : 2 ≤ (Finset.univ : Finset (Fin (d i))).card := by simpa using hd
  obtain ⟨T,hST,_,hT⟩ := Finset.exists_subsuperset_card_eq S.subset_univ hS hd'
  obtain ⟨a,b,hab,ht⟩ := Finset.card_eq_two.mp hT
  refine ⟨a,b,hab,fun j haj hbj => ?_⟩
  by_cases hj : gramEigenvalues ψ i j = 0
  · exact hj
  · have H := hST (show j ∈ S from by simp [S,hj])
    rw [ht] at H
    simp [haj,hbj] at H

theorem gram_eigenzero_contract (ψ : PureState d) (i : Fin n) (a : Fin (d i))
    (h : gramEigenvalues ψ i a = 0) :
    rankContract ψ i (fun k => star ((gramPhysicalBasis ψ i).coef k a)) = 0 := by
  classical
  have H := gram_local_schmidt ψ i a a
  simp only [if_true,h,Complex.ofReal_zero] at H
  unfold onePartyGram at H
  simp_rw [oneCoordinate_amp,eq7_normsq_mul,← Complex.ofReal_sum] at H
  have hh := Complex.ofReal_injective (show (↑(∑ z, ‖rankContract ψ i
    (fun k => star ((gramPhysicalBasis ψ i).coef k a)) z‖^2) : ℂ) = ↑(0 : ℝ) from H)
  by_contra hn
  exact (contractionWeight_pos ψ i _ hn).ne' hh

theorem global_local_basis_zero_outside (ψ : PureState d) (i : Fin n)
    (V : ∀ j, Basis (d j)) (hV : V i = gramPhysicalBasis ψ i) (a : Word d)
    (hz : gramEigenvalues ψ i (a i) = 0) :
    (toLocalCoordinates V ψ).amp a = 0 := by
  change (∑ z : Word d, (∏ j, star ((V j).coef (z j) (a j))) * ψ.amp z) = 0
  rw [bornAmplitude_contract ψ i,hV,gram_eigenzero_contract ψ i _ hz]
  simp

end SingleCopyGisin
#print axioms SingleCopyGisin.genuine_local_dimension
#print axioms SingleCopyGisin.rank_two_support_indices
#print axioms SingleCopyGisin.global_local_basis_zero_outside
