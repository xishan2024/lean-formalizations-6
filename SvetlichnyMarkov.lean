module

public import SvetlichnyTraceMean

@[expose] public section

namespace SingleCopyGisin.Svetlichny.RankOne
open scoped Matrix MatrixOrder ComplexOrder BigOperators
open Matrix
noncomputable section

variable {d n : ℕ} {A : Type} [Fintype A] [NeZero d] (M : Frame (Fin d) A)

omit [NeZero d] in
def dual (u : Ray d) : Ray d :=
  ⟨star u.val,by simpa [energy] using u.property⟩

omit [NeZero d] in
theorem overlap_value (u v : Ray d) :
    value (dual u) (proj v) = ‖∑ i, v.val i * u.val i‖^2 := by
  have h : star u.val ⬝ᵥ star v.val = star (v.val ⬝ᵥ u.val) := by
    simp only [dotProduct,star_sum,star_mul,Pi.star_apply]
  simp only [value,dual,proj,star_star,vecMulVec_mul_vecMulVec,vecMulVec_smul,
    trace_smul,trace_vecMulVec,h,smul_eq_mul]
  rw [dotProduct_comm,Complex.star_def,Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re]
  rw [dotProduct_comm]
  rfl

theorem normalized (x : Fin d → ℂ) (v : Ray d) :
    ‖∑ i, v.val i*x i‖^2 = energy x * value (dual (ray x)) (proj v) := by
  have he : ∑ i, v.val i*x i =
      (Real.sqrt (energy x) : ℂ) * ∑ i, v.val i * (ray x).val i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_left_comm,recover]
  rw [he,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (energy_nonneg _),overlap_value]

theorem large_value (s : Fin n → A) (x : Fin d → ℂ) (b t : ℝ)
    (h : t*energy x < ∑ j, ‖∑ i, (ray (M.row (s j))).val i*x i‖^2) :
    b+t ≤ value (dual (ray x)) (shifted M b s) := by
  have hh (u : Ray d) :
      value u (∑ i, proj (ray (M.row (s i)))) = ∑ i, value u (proj (ray (M.row (s i)))) := by
    simp only [value,Finset.mul_sum,trace_sum,Complex.re_sum]
  simp_rw [normalized] at h
  rw [← Finset.mul_sum,mul_comm t] at h
  rw [shifted,value_add,value_smul,value_one,mul_one,hh]
  exact add_le_add le_rfl (lt_of_mul_lt_mul_left h (energy_nonneg _)).le

theorem tail {b t : ℝ} (hb : 0 < b) (ht : 0 ≤ t) (k n : ℕ) :
    (M.sampling.sample n).prob (fun s => ¬ ∀ x : Fin d → ℂ,
      (∑ j, ‖∑ i, (ray (M.row (s j))).val i*x i‖^2) ≤ t*energy x) * (b+t)^k ≤
        factor d k b ^ n * (b^k * d) := by
  classical
  refine le_trans ?_ (mean_power M hb k n)
  unfold Distribution.prob Distribution.mean
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro s _
  have h := shifted_positive M hb.le s
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ((M.sampling.sample n).nonneg s)
  dsimp only
  split
  · rename_i he
    obtain ⟨x,hx⟩ := not_forall.mp he
    rw [one_mul]
    exact (power_lower h (by positivity) (large_value M s x b t (lt_of_not_ge hx)) k).trans
      (dominated _ (h.pow k))
  · rw [zero_mul]
    exact (Complex.nonneg_iff.mp (h.pow k).trace_nonneg).1

end
end SingleCopyGisin.Svetlichny.RankOne
