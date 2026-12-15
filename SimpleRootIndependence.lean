module

public import DoubleRootDet

@[expose] public section

namespace SingleCopyGisin.PairPencil
open scoped Matrix

theorem minor_sum_of_two_products (a b : Fin 2 → Fin 2 → ℂ) (c d : ℂ) :
    minor2 (fun x y => c * productColumns a b 0 x y + d * productColumns a b 1 x y) =
      c*d*minor2 (factorColumns a)*minor2 (factorColumns b) := by
  unfold minor2 productColumns factorColumns
  ring

/-- In the two distinct product-root chart, an entangled vector in the
pencil forces the local factors of both roots to be independent. -/
theorem root_factors_independent_from_entangled
    (K : Fin 2 → Fin 2 → Fin 2 → ℂ) (r s z : ℂ) (hrs : r ≠ s)
    (a b : Fin 2 → Fin 2 → ℂ)
    (h : changePencil K (pencilRootColumns r s) = productColumns a b)
    (hz : minor2 (fun x y => K 0 x y + z*K 1 x y) ≠ 0) :
    minor2 (factorColumns a) ≠ 0 ∧ minor2 (factorColumns b) ≠ 0 := by
  let c := (s-z)/(s-r)
  let d := (z-r)/(s-r)
  have hn := sub_ne_zero.mpr hrs.symm
  have heq : (fun x y => K 0 x y + z*K 1 x y) =
      fun x y => c * productColumns a b 0 x y + d * productColumns a b 1 x y := by
    funext x y
    have hr := (pencilRootColumns_eval K r s x y).1
    have hs := (pencilRootColumns_eval K r s x y).2
    rw [h] at hr hs
    rw [hr,hs]
    dsimp [c,d]
    field_simp [hn]
    ring
  rw [heq,minor_sum_of_two_products] at hz
  exact ⟨right_ne_zero_of_mul (left_ne_zero_of_mul hz),right_ne_zero_of_mul hz⟩

theorem determinant_nonzero_gram_diagonal
    (a : Fin 2 → Fin 2 → ℂ) (h : minor2 (factorColumns a) ≠ 0) (j : Fin 2) :
    gram a j j ≠ 0 := by
  intro H
  have eq : (Complex.normSq (a j 0) : ℂ) + (Complex.normSq (a j 1) : ℂ) = 0 := by
    simpa only [gram,Fin.sum_univ_two,Complex.mul_conj,Complex.star_def] using H
  have hh : Complex.normSq (a j 0) + Complex.normSq (a j 1) = 0 := by
    exact Complex.ofReal_injective (by simpa only [Complex.ofReal_add,Complex.ofReal_zero] using eq)
  have h0 : a j 0 = 0 := Complex.normSq_eq_zero.mp (by
    linarith [Complex.normSq_nonneg (a j 0),Complex.normSq_nonneg (a j 1)])
  have h1 : a j 1 = 0 := Complex.normSq_eq_zero.mp (by
    linarith [Complex.normSq_nonneg (a j 0),Complex.normSq_nonneg (a j 1)])
  apply h
  fin_cases j
  · change a 0 0 = 0 at h0
    change a 0 1 = 0 at h1
    simp [minor2,factorColumns,h0,h1]
  · change a 1 0 = 0 at h0
    change a 1 1 = 0 at h1
    simp [minor2,factorColumns,h0,h1]


end SingleCopyGisin.PairPencil
#print axioms SingleCopyGisin.PairPencil.root_factors_independent_from_entangled

#print axioms SingleCopyGisin.PairPencil.determinant_nonzero_gram_diagonal
