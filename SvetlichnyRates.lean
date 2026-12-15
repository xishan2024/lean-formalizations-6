module

public import SvetlichnyConcentration

@[expose] public section

namespace SingleCopyGisin.Svetlichny
open scoped BigOperators Topology
open Filter
noncomputable section

theorem mesh_rate (L : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ a : ℕ in atTop, meshError (a^2) (a^10) L ≤ η^2 := by
  have ht : Tendsto (fun a : ℕ => (a : ℝ)^2*η^2) atTop atTop :=
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop).atTop_mul_const
      (by positivity)
  filter_upwards [ht.eventually (eventually_ge_atTop (288*L)),eventually_gt_atTop 0] with a ha h
  have he : meshError (a^2) (a^10) L = 288*L/(a:ℝ)^2 := by
    unfold meshError
    push_cast
    field_simp
    ring
  rw [he,div_le_iff₀ (by positivity : 0 < (a:ℝ)^2),mul_comm (η^2)]
  exact ha

theorem sample_rate {r ε : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (hε : 0 < ε) :
    ∀ᶠ a : ℕ in atTop, ε/4 + ε/4 + 3*((↑(a^2 : ℕ) : ℝ)*r^a)*(↑(a^2 : ℕ) : ℝ)^3 < ε := by
  filter_upwards [(tendsto_pow_const_mul_const_pow_of_lt_one 8 hr hr').eventually_lt_const
    (show 0 < ε/6 by positivity)] with a ha
  push_cast
  linarith

theorem entropy_rate (m : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ a : ℕ in atTop, (m : ℝ)*(2*(↑(a^10 : ℕ) : ℝ)+1)^(6*a^2*a^3)*
      (2*Real.exp (-(c*(↑(a^2 : ℕ) : ℝ)^3))) < 1 := by
  by_cases hm : m = 0
  · simp [hm]
  have ht : Tendsto (fun a : ℕ => (a : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop 3),
    ht.eventually (eventually_ge_atTop (2*(m:ℝ))),
    ht.eventually (Real.isLittleO_log_id_atTop.bound (show 0 < c/68 by positivity))] with a h h' hl
  have ha : 1 ≤ (a:ℝ) := by linarith
  have hap : 0 < (a:ℝ) := by linarith
  simp only [Real.norm_eq_abs,id,abs_of_nonneg hap.le,abs_of_nonneg (Real.log_nonneg ha)] at hl
  have he : 2*(a:ℝ)^10+1 ≤ (a:ℝ)^11 := by
    linarith [one_le_pow₀ (n := 10) ha,mul_le_mul_of_nonneg_right h (pow_nonneg hap.le 10)]
  have he' := Real.log_le_log (by positivity) he
  rw [Real.log_pow] at he'
  have hp : Real.log (2*(m:ℝ)) ≤ (a:ℝ)^5*Real.log a :=
    (Real.log_le_log (by positivity) h').trans
      (le_mul_of_one_le_left (Real.log_nonneg ha) (one_le_pow₀ ha))
  push_cast at he' ⊢
  rw [Real.exp_neg]
  have hx : 2*(m:ℝ)*(2*(a:ℝ)^10+1)^(6*a^2*a^3) < Real.exp (c*((a:ℝ)^2)^3) := by
    rw [← Real.log_lt_iff_lt_exp (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_pow]
    push_cast
    linarith [mul_le_mul_of_nonneg_left he' (show (0:ℝ) ≤ (a:ℝ)^5 by positivity),
      mul_le_mul_of_nonneg_left hl (show (0:ℝ) ≤ (a:ℝ)^5 by positivity),
      show 0 < c*(a:ℝ)^6 by positivity]
  rw [← mul_assoc,mul_inv_lt_iff₀ (Real.exp_pos _),one_mul]
  linarith

end
end SingleCopyGisin.Svetlichny
