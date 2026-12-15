module

public import ActualPencilOpen
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Topology.Perfect

@[expose] public section

namespace SingleCopyGisin.PairPencil
open scoped Matrix BigOperators
open Polynomial

def affineSourceRay (z : ℂ) (i : Fin 2) : ℂ := if i = 0 then 1 else z

noncomputable def affineMinorPolynomial (K : Fin 2 → Fin 2 → Fin 2 → ℂ) : ℂ[X] :=
  C (minor2 (K 0)) +
    C (K 0 0 0 * K 1 1 1 + K 1 0 0 * K 0 1 1 -
      K 0 0 1 * K 1 1 0 - K 1 0 1 * K 0 1 0) * X + C (minor2 (K 1)) * X^2

theorem affineMinorPolynomial_eval (K : Fin 2 → Fin 2 → Fin 2 → ℂ) (z : ℂ) :
    (affineMinorPolynomial K).eval z = minor2 (pencilContract K (affineSourceRay z)) := by
  simp [affineMinorPolynomial,minor2,pencilContract,Fin.sum_univ_two,affineSourceRay]
  ring

theorem affineMinorPolynomial_nonzero (K : Fin 2 → Fin 2 → Fin 2 → ℂ)
    (hK : ∃ x, minor2 (pencilContract K x) ≠ 0) :
    affineMinorPolynomial K ≠ 0 := by
  intro hz
  obtain ⟨u,hu⟩ := hK
  apply hu
  by_cases h : u 0 = 0
  · have hc := congrArg (fun p : ℂ[X] => p.coeff 2) hz
    have hd : minor2 (K 1) = 0 := by
      simpa [affineMinorPolynomial,coeff_add,coeff_C_mul,coeff_X_pow] using hc
    have he : minor2 (pencilContract K u) = (u 1)^2 * minor2 (K 1) := by
      simp only [minor2,pencilContract,Fin.sum_univ_two,h,mul_zero,zero_add]
      ring
    rw [he,hd,mul_zero]
  · have hc := congrArg (Polynomial.eval (u 1/u 0)) hz
    rw [affineMinorPolynomial_eval,eval_zero] at hc
    have eq (a b : Fin 2) : pencilContract K u a b =
        u 0 * pencilContract K (affineSourceRay (u 1/u 0)) a b := by
      simp only [pencilContract,Fin.sum_univ_two,affineSourceRay,ite_true,
        if_neg (show (1 : Fin 2) ≠ 0 by decide),mul_one]
      field_simp [h]
    have he : minor2 (pencilContract K u) =
        (u 0)^2 * minor2 (pencilContract K (affineSourceRay (u 1/u 0))) := by
      simp only [minor2]
      rw [eq 0 0,eq 1 1,eq 0 1,eq 1 0]
      ring
    rw [he,hc,mul_zero]

theorem bad_affine_minor_finite (K : Fin 2 → Fin 2 → Fin 2 → ℂ)
    (hK : ∃ x, minor2 (pencilContract K x) ≠ 0) :
    {z : ℂ | minor2 (pencilContract K (affineSourceRay z)) = 0}.Finite := by
  simpa only [Polynomial.IsRoot,affineMinorPolynomial_eval] using
    Polynomial.finite_setOf_isRoot (affineMinorPolynomial_nonzero K hK)

theorem affine_minor_nonzero_dense (K : Fin 2 → Fin 2 → Fin 2 → ℂ)
    (hK : ∃ x, minor2 (pencilContract K x) ≠ 0) :
    Dense {z : ℂ | minor2 (pencilContract K (affineSourceRay z)) ≠ 0} := by
  apply (dense_univ.diff_finite (bad_affine_minor_finite K hK)).mono
  intro z hz
  exact hz.2

#print axioms affine_minor_nonzero_dense
end SingleCopyGisin.PairPencil
