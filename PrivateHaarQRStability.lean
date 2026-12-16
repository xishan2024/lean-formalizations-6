module

public import Mathlib.Analysis.InnerProductSpace.Orthonormal

@[expose] public section

namespace SingleCopyGisin.Svetlichny.PrivateHaar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

noncomputable def qrNormalize (x : E) : E := (((‖x‖ : ℝ)⁻¹ : ℝ) : ℂ) • x

theorem qrNormalize_norm {x : E} (hx : x ≠ 0) : ‖qrNormalize x‖ = 1 := by
  have hm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  rw [qrNormalize,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),inv_mul_cancel₀ hm]

theorem qrNormalize_gap {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    ‖qrNormalize x - qrNormalize y‖ ≤ 2 * ‖x-y‖ / ‖x‖ := by
  have hx' : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hy' : 0 < ‖y‖ := norm_pos_iff.mpr hy
  let a : ℝ := ‖x‖
  let b : ℝ := ‖y‖
  have ha : 0 < a := hx'
  have hb : 0 < b := hy'
  have hdecomp : qrNormalize x - qrNormalize y =
      ((a⁻¹ : ℝ) : ℂ) • (x-y) + (((a⁻¹-b⁻¹ : ℝ) : ℂ) • y) := by
    unfold qrNormalize a b
    simp [smul_sub,sub_smul] <;> abel
  have hs : |a⁻¹-b⁻¹| * b = |a-b| / a := by
    calc
      _ = |(a⁻¹-b⁻¹)*b| := by rw [abs_mul,abs_of_pos hb]
      _ = |(b-a)/a| := by congr 1; field_simp
      _ = _ := by rw [abs_div, abs_of_pos ha, abs_sub_comm]
  rw [hdecomp]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr ha.le)]
  change a⁻¹*‖x-y‖ + |a⁻¹-b⁻¹| * b ≤ 2*‖x-y‖/a
  rw [hs]
  have h := div_le_div_of_nonneg_right (abs_norm_sub_norm_le x y) ha.le
  change |a-b| / a ≤ ‖x-y‖ / a at h
  rw [inv_mul_eq_div, mul_div_assoc, two_mul]
  linarith

noncomputable def qrResidue (u y : E) : E := y - inner ℂ u y • u

theorem qrResidue_firstFilter {u v y : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖qrResidue u y - qrResidue v y‖ ≤ 2 * ‖u-v‖ * ‖y‖ := by
  have hdecomp : qrResidue u y - qrResidue v y =
      -(inner ℂ (u-v) y • u + inner ℂ v y • (u-v)) := by
    simp [qrResidue, inner_sub_left, smul_sub, sub_smul] <;> abel
  rw [hdecomp,norm_neg]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,hu,mul_one]
  have h₁ : ‖inner ℂ (u-v) y‖ ≤ ‖u-v‖*‖y‖ := norm_inner_le_norm _ _
  have h₂ : ‖inner ℂ v y‖ * ‖u-v‖ ≤ ‖y‖ * ‖u-v‖ := by
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    simpa [hv] using (norm_inner_le_norm v y)
  linarith [show ‖y‖ * ‖u-v‖ = ‖u-v‖ * ‖y‖ from mul_comm _ _]

theorem qrResidue_secondFilter {u y z : E} (hu : ‖u‖ = 1) :
    ‖qrResidue u y - qrResidue u z‖ ≤ 2 * ‖y-z‖ := by
  have hdecomp : qrResidue u y - qrResidue u z = (y-z)-inner ℂ u (y-z) • u := by
    simp [qrResidue, inner_sub_right, sub_smul] <;> abel
  rw [hdecomp]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,hu,mul_one]
  have h : ‖inner ℂ u (y-z)‖ ≤ ‖y-z‖ := by
    simpa [hu] using (norm_inner_le_norm u (y-z))
  linarith

/-- Quantitative two-column QR stability on the good-norm event.
    A radius of order sqrt(N) makes each displayed Lipschitz constant
    of order 1/sqrt(N), with fixed relative upper and lower bounds. -/
theorem qrTwoColumns_goodNorm_gap {x x' y y' : E} {a b M : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hxa : a ≤ ‖x‖)
    (hx' : x' ≠ 0)
    (hres : b ≤ ‖qrResidue (qrNormalize x) y‖)
    (hres' : qrResidue (qrNormalize x') y' ≠ 0) (hM : ‖y'‖ ≤ M) :
    ‖qrNormalize x - qrNormalize x'‖ ≤ (2/a)*‖x-x'‖ ∧
    ‖qrNormalize (qrResidue (qrNormalize x) y) -
      qrNormalize (qrResidue (qrNormalize x') y')‖
      ≤ (4/b)*‖y-y'‖ + (8*M/(a*b))*‖x-x'‖ := by
  have hx : x ≠ 0 := norm_pos_iff.mp (ha.trans_le hxa)
  have hq : ‖qrNormalize x - qrNormalize x'‖ ≤ (2/a)*‖x-x'‖ := by
    refine (qrNormalize_gap hx hx').trans ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) ha hxa
  refine ⟨hq,?_⟩
  let r := qrResidue (qrNormalize x) y
  let s := qrResidue (qrNormalize x') y'
  have hρ : ‖r - s‖ ≤ 2*‖y-y'‖ + 2*((2/a)*‖x-x'‖)*M := by
    let t := qrResidue (qrNormalize x) y'
    rw [show r-s = (r-t)+(t-s) by abel]
    apply (norm_add_le _ _).trans
    apply add_le_add (qrResidue_secondFilter (qrNormalize_norm hx))
    exact (qrResidue_firstFilter (qrNormalize_norm hx) (qrNormalize_norm hx')).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hq (by positivity)) hM (norm_nonneg _) (by positivity))
  have hr : r ≠ 0 := norm_pos_iff.mp (hb.trans_le hres)
  calc
    _ ≤ 2*‖r-s‖/‖r‖ := qrNormalize_gap hr hres'
    _ ≤ 2*‖r-s‖/b := div_le_div_of_nonneg_left (by positivity) hb hres
    _ ≤ _ := by
      apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hρ (by positivity)) hb.le).trans
      apply le_of_eq
      ring

#print axioms qrNormalize_gap
#print axioms qrTwoColumns_goodNorm_gap

section QRTransport
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

@[simp] theorem qrNormalize_iso (A : E ≃ₗᵢ[ℂ] E) (x : E) :
    qrNormalize (A x) = A (qrNormalize x) := by
  simp [qrNormalize]

@[simp] theorem qrResidue_iso (A : E ≃ₗᵢ[ℂ] E) (u y : E) :
    qrResidue (A u) (A y) = A (qrResidue u y) := by
  simp [qrResidue, A.inner_map_map]

noncomputable def qrPair (p : E × E) : Fin 2 → E :=
  ![qrNormalize p.1, qrNormalize (qrResidue (qrNormalize p.1) p.2)]

theorem qrPair_iso (A : E ≃ₗᵢ[ℂ] E) (p : E × E) (i : Fin 2) :
    qrPair (A p.1, A p.2) i = A (qrPair p i) := by
  fin_cases i <;> simp [qrPair]

theorem qrPair_orthonormal (p : E × E) (h₁ : p.1 ≠ 0)
    (h₂ : qrResidue (qrNormalize p.1) p.2 ≠ 0) : Orthonormal ℂ (qrPair p) := by
  have hn := qrNormalize_norm h₁
  have hr := qrNormalize_norm h₂
  have ho : inner ℂ (qrNormalize p.1) (qrResidue (qrNormalize p.1) p.2) = 0 := by
    simp [qrResidue,inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,hn]
  have ho' : inner ℂ (qrNormalize p.1) (qrNormalize (qrResidue (qrNormalize p.1) p.2)) = 0 := by
    change inner ℂ (qrNormalize p.1) (((((‖qrResidue (qrNormalize p.1) p.2‖)⁻¹ : ℝ) : ℂ)) • qrResidue (qrNormalize p.1) p.2) = 0
    rw [inner_smul_right, ho, mul_zero]
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [qrPair,inner_self_eq_norm_sq_to_K,hn,hr,ho',← inner_conj_symm]

#print axioms qrPair_iso
#print axioms qrPair_orthonormal
end QRTransport

end SingleCopyGisin.Svetlichny.PrivateHaar
