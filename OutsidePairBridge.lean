module

public import PairEdgeConstruction

@[expose] public section

namespace SingleCopyGisin
open scoped BigOperators
variable {n : ℕ}

namespace PairFrame
variable (F : QubitFrame n)

abbrev Spectators := {j : Fin n // j ≠ F.first ∧ j ≠ F.second}

/-- Split a physical word into active-pair coordinates and spectator coordinates. -/
def wordSplit : (Fin n → Fin 2) ≃ (Fin 2 × Fin 2) × (F.Spectators → Fin 2) where
  toFun z := ((z F.first,z F.second),fun i => z i.val)
  invFun z i :=
    if h₁ : i = F.first then z.1.1
    else if h₂ : i = F.second then z.1.2
    else z.2 ⟨i,h₁,h₂⟩
  left_inv z := by
    funext i
    by_cases h₁ : i = F.first
    · subst i; simp
    · by_cases h₂ : i = F.second
      · subst i; simp [F.distinct.symm]
      · simp [h₁,h₂]
  right_inv z := by
    rcases z with ⟨⟨a,b⟩,t⟩
    apply Prod.ext
    · apply Prod.ext
      · simp
      · simp [F.distinct.symm]
    · funext i
      simp [i.property.1,i.property.2]

@[simp] theorem wordSplit_symm_first (a b : Fin 2) (v : F.Spectators → Fin 2) :
    F.wordSplit.symm ((a,b),v) F.first = a := by simp [wordSplit]

@[simp] theorem wordSplit_symm_second (a b : Fin 2) (v : F.Spectators → Fin 2) :
    F.wordSplit.symm ((a,b),v) F.second = b := by simp [wordSplit,F.distinct.symm]

@[simp] theorem wordSplit_symm_spectator (a b : Fin 2) (v : F.Spectators → Fin 2)
    (i : F.Spectators) :
    F.wordSplit.symm ((a,b),v) i.val = v i := by simp [wordSplit,i.property.1,i.property.2]

noncomputable def spectatorBras (i : F.Spectators) (z : Fin 2) : ℂ :=
  star ((F.input i.val).coef z (F.outcome i.val))

theorem spectatorProd_eq (z : Fin n → Fin 2) :
    F.spectatorProd z = ∏ i : F.Spectators, F.spectatorBras i (z i.val) := by
  classical
  let S := (Finset.univ.erase F.first).erase F.second
  have HS (i : Fin n) : i ∈ S ↔ i ≠ F.first ∧ i ≠ F.second := by
    simp [S,and_comm]
  let E : S ≃ F.Spectators :=
    ⟨fun i => ⟨i.val,(HS i.val).mp i.property⟩,fun i => ⟨i.val,(HS i.val).mpr i.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  rw [← E.prod_comp]
  exact (Finset.prod_coe_sort S (fun i : Fin n => star ((F.input i).coef (z i) (F.outcome i)))).symm

/-- Computational 2×2 coefficients are exactly the raw contracted tensor
    entries on the spectator bras, prior to the Schmidt basis change. -/
theorem pairAmplitude_computational_as_contraction (ψ : QubitState n) (a b : Fin 2) :
    F.pairAmplitude ψ (computationalBasis 2) (computationalBasis 2) a b =
      ∑ t : F.Spectators → Fin 2, ψ.amp (F.wordSplit.symm ((a,b),t)) *
        ∏ i : F.Spectators, F.spectatorBras i (t i) := by
  classical
  unfold pairAmplitude
  simp_rw [F.prod_coeff_split,F.spectatorProd_eq]
  rw [← F.wordSplit.symm.sum_comp,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [F.wordSplit_symm_first,F.wordSplit_symm_second,F.wordSplit_symm_spectator]
  have H (i j : Fin 2) : star ((computationalBasis 2).coef i j) =
      if i = j then (1 : ℂ) else 0 := by
    by_cases h : i = j <;> simp [computationalBasis,HighRank.unitCoord,h]
  simp only [H]
  simp_rw [ite_mul,one_mul,zero_mul]
  rw [Finset.sum_eq_single a]
  · simp only [if_true]
    rw [Finset.sum_eq_single b]
    · simp only [if_true]
      apply Finset.sum_congr rfl; intro t _; ring
    · intro j _ hj; simp [hj]
    · simp
  · intro i _ hi; simp [hi]
  · simp

end PairFrame
end SingleCopyGisin

#print axioms SingleCopyGisin.PairFrame.pairAmplitude_computational_as_contraction
