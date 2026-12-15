module

public import RankSuppression
public import EqualEndpoint

@[expose] public section

namespace SingleCopyGisin
open scoped BigOperators
open HighRank
variable {k : ℕ}

def eq7Embed (a b : Fin k) (v : Fin 2 → ℂ) (x : Fin k) : ℂ :=
  if x = a then v 0 else if x = b then v 1 else 0

@[simp] theorem eq7Embed_at_a (a b : Fin k) (v : Fin 2 → ℂ) :
    eq7Embed a b v a = v 0 := by simp [eq7Embed]

@[simp] theorem eq7Embed_at_b (a b : Fin k) (hab : a ≠ b) (v : Fin 2 → ℂ) :
    eq7Embed a b v b = v 1 := by simp [eq7Embed,hab.symm]

theorem eq7_sum_two_support {R : Type*} [AddCommMonoid R] (a b : Fin k) (hab : a ≠ b)
    (f : Fin k → R) (hf : ∀ i, i ≠ a → i ≠ b → f i = 0) :
    (∑ i, f i) = f a + f b := by
  have hs : ({a,b} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hs]
  · simp [hab]
  · intro i _ hi
    apply hf i <;> intro h <;> apply hi <;> simp [h]

theorem eq7_embed_inner (a b : Fin k) (hab : a ≠ b) (u v : Fin 2 → ℂ) :
    (∑ x, star (eq7Embed a b u x) * eq7Embed a b v x) =
    ∑ x : Fin 2, star (u x) * v x := by
  rw [eq7_sum_two_support a b hab]
  · simp [hab,Fin.sum_univ_two]
  · intro i h₁ h₂
    simp [eq7Embed,h₁,h₂]

noncomputable def pairBasisCoeff (a b : Fin k) (V : Basis 2) (x y : Fin k) : ℂ :=
  if y = a then eq7Embed a b (fun x => V.coef x 0) x
  else if y = b then eq7Embed a b (fun x => V.coef x 1) x
  else unitCoord y x

noncomputable def pairBasis (a b : Fin k) (hab : a ≠ b) (V : Basis 2) : Basis k where
  coef := pairBasisCoeff a b V
  inner y z := by
    by_cases hy : y = a
    · subst y
      by_cases hz : z = a
      · subst z; simp only [pairBasisCoeff,if_pos rfl,if_true,if_true]
        rw [eq7_embed_inner a b hab,V.inner]; simp
      · by_cases hzb : z = b
        · subst z
          simp only [pairBasisCoeff,if_pos rfl,if_true,if_neg hab.symm,if_neg hab]
          rw [eq7_embed_inner a b hab,V.inner] <;> simp
        · simp only [pairBasisCoeff,if_pos rfl,if_true,if_neg hz,if_neg hzb,if_neg (Ne.symm hz)]
          rw [Finset.sum_eq_single z]
          · simp [unitCoord,eq7Embed,hz,hzb]
          · intro x _ hx
            simp [unitCoord,hx]
          · simp
    · by_cases hyb : y = b
      · subst y
        by_cases hz : z = a
        · subst z
          simp only [pairBasisCoeff,if_pos rfl,if_true,if_neg hab.symm]
          rw [eq7_embed_inner a b hab,V.inner] <;> simp
        · by_cases hzb : z = b
          · subst z
            simp only [pairBasisCoeff,if_pos rfl,if_true,if_neg hab.symm]
            rw [eq7_embed_inner a b hab,V.inner] <;> simp
          · simp only [pairBasisCoeff,if_pos rfl,if_true,if_neg hab.symm,if_neg hz,if_neg hzb,if_neg (Ne.symm hzb)]
            rw [Finset.sum_eq_single z]
            · simp [unitCoord,eq7Embed,hz,hzb]
            · intro x _ hx
              simp [unitCoord,hx]
            · simp
      · simp only [pairBasisCoeff,if_neg hy,if_neg hyb]
        rw [Finset.sum_eq_single y]
        · simp only [unitCoord,if_pos rfl,if_true,star_one,one_mul]
          by_cases hzy : z = y
          · subst z; simp [pairBasisCoeff,unitCoord,hy,hyb]
          · by_cases hza : z = a <;> by_cases hzb : z = b <;>
              simp [pairBasisCoeff,unitCoord,hza,hzb,eq7Embed,hy,hyb,hzy,(Ne.symm hzy)]
        · intro x _ hx
          simp [unitCoord,hx]
        · simp

@[simp] theorem pairBasis_col_a (a b : Fin k) (hab : a ≠ b) (V : Basis 2) :
    (fun x => (pairBasis a b hab V).coef x a) = eq7Embed a b (fun x => V.coef x 0) := by
  funext x
  simp [pairBasis,pairBasisCoeff]

@[simp] theorem pairBasis_col_b (a b : Fin k) (hab : a ≠ b) (V : Basis 2) :
    (fun x => (pairBasis a b hab V).coef x b) = eq7Embed a b (fun x => V.coef x 1) := by
  funext x
  simp [pairBasis,pairBasisCoeff,hab.symm]

theorem pairBasis_col_other (a b : Fin k) (hab : a ≠ b) (V : Basis 2) (i : Fin k)
    (h₀ : i ≠ a) (h₁ : i ≠ b) : (fun x => (pairBasis a b hab V).coef x i) = unitCoord i := by
  funext x
  simp [pairBasis,pairBasisCoeff,h₀,h₁]

end SingleCopyGisin
#print axioms SingleCopyGisin.pairBasis
