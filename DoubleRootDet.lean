module

public import PencilOutputBasis
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

namespace SingleCopyGisin.PairPencil
open scoped Matrix

theorem normalized_double_root_from_tangent
    (K : Fin 2 → Fin 2 → Fin 2 → ℂ) (α : ℂ) (hα : α ≠ 0)
    (hK : ∀ a b, K 0 a b = if a = 0 ∧ b = 0 then α else 0)
    (hquad : minor2 (K 1) ≠ 0)
    (htangent : minor2 (K 0 + K 1) = minor2 (K 1)) :
    Function.Injective (reducedB K) ∧ Function.Injective (reducedB (swapOutput K)) := by
  have hzero : α * K 1 1 1 = 0 := by
    simp only [minor2,Pi.add_apply,hK] at htangent
    norm_num at htangent
    exact mul_eq_zero.mpr htangent
  have h11 := (mul_eq_zero.mp hzero).resolve_left hα
  have hbc : K 1 0 1 * K 1 1 0 ≠ 0 := by simpa [minor2,h11] using hquad
  exact double_root_physical_injective K α hα hK h11
    (left_ne_zero_of_mul hbc) (right_ne_zero_of_mul hbc)

/-- A nonzero pivot at a simple product root yields the exact two affine
factor rays; this is the matrix identity used with the holomorphic charts. -/
theorem pivot_product_root (K : Mat2) (h : minor2 K = 0) (hp : K 0 0 ≠ 0) :
    ∀ i j, K i j =
      K 0 0 * (if i = 0 then 1 else K 1 0 / K 0 0) *
        (if j = 0 then 1 else K 0 1 / K 0 0) := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num
  · field_simp [hp]
  · field_simp [hp]
  · field_simp [hp]
    simp [minor2] at h
    linear_combination h

/-- A single affine coordinate choice avoids the zero hyperplane of both
nonzero factor vectors. This supplies a common product-pivot chart. -/
theorem two_factors_common_affine_chart (a b c d : ℂ)
    (h₁ : a ≠ 0 ∨ b ≠ 0) (h₂ : c ≠ 0 ∨ d ≠ 0) :
    ∃ t : ℂ, a + t*b ≠ 0 ∧ c + t*d ≠ 0 := by
  have H (a b : ℂ) (h : a ≠ 0 ∨ b ≠ 0) (u v : ℂ)
      (hu : a+u*b=0) (hv : a+v*b=0) : u = v := by
    have hb : b ≠ 0 := by
      intro hz
      have ha : a = 0 := by simpa [hz] using hu
      exact h.elim (fun e => e ha) (fun e => e hz)
    apply mul_right_cancel₀ hb
    linear_combination hu-hv
  by_contra! Hno
  rcases em (a+0*b = 0) with ha | ha

  · have h01 : a+1*b ≠ 0 := fun Hq => zero_ne_one (H a b h₁ 0 1 ha Hq)
    have h02 : a+2*b ≠ 0 := fun Hq => (by norm_num : (0:ℂ) ≠ 2) (H a b h₁ 0 2 ha Hq)
    exact (by norm_num : (1:ℂ) ≠ 2) (H c d h₂ 1 2 (Hno 1 h01) (Hno 2 h02))
  · have hc := Hno 0 ha
    have h01 : c+1*d ≠ 0 := fun Hq => zero_ne_one (H c d h₂ 0 1 hc Hq)
    have h02 : c+2*d ≠ 0 := fun Hq => (by norm_num : (0:ℂ) ≠ 2) (H c d h₂ 0 2 hc Hq)
    exact (by norm_num : (1:ℂ) ≠ 2) (H a b h₁ 1 2 (by by_contra h; exact h01 (Hno 1 h)) (by by_contra h; exact h02 (Hno 2 h)))

end SingleCopyGisin.PairPencil
#print axioms SingleCopyGisin.PairPencil.normalized_double_root_from_tangent
#print axioms SingleCopyGisin.PairPencil.pivot_product_root
#print axioms SingleCopyGisin.PairPencil.two_factors_common_affine_chart
