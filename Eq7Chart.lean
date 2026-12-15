module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic

@[expose] public section

open scoped BigOperators
namespace SingleCopyGisin
section UnequalChart
open Filter

noncomputable def chartCost (p q : ℝ) (z v : ℂ) : ℝ :=
  ‖(p : ℂ)*z - (q : ℂ)*v‖^2 / ((p * ‖z‖^2 + q)*(1+‖v‖^2))

theorem chart_cost_zero (p q : ℝ) (hq : q ≠ 0) (z : ℂ) :
    chartCost p q z ((p/q : ℝ)*z) = 0 := by
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq
  have h : (p : ℂ)*z - (q : ℂ)*((p/q : ℝ)*z) = 0 := by
    push_cast
    field_simp [hq'] <;> ring
  unfold chartCost
  rw [h, norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0), zero_div]

/-- The unequal-weight finite chart path begins with a small mismatch and
then follows exact zero-cost projective steps to an arbitrary specified ray. -/
theorem chart_path_finite_target (p q : ℝ) (hq : 0 < q) (hp : q < p)
    (z : ℂ) (ε : ℝ) (hε : 0 < ε) :
    ∃ (N : ℕ) (v : ℕ → ℂ), v N = z ∧ chartCost p q 0 (v 0) < ε ∧
      ∀ j < N, chartCost p q (v j) (v (j+1)) = 0 := by
  have hp0 := hq.trans hp
  have ha : 0 ≤ q/p := by positivity
  have ha1 : q/p < 1 := (div_lt_one hp0).mpr hp
  have ht : Tendsto (fun n : ℕ => (((q/p : ℝ)^n : ℝ) : ℂ)*z) atTop (nhds 0) := by
    simpa only [Complex.ofReal_zero, zero_mul, Function.comp_apply] using
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_pow_atTop_nhds_zero_of_lt_one ha ha1)).mul_const z)
  have hc : ContinuousAt (chartCost p q 0) 0 := by
    unfold chartCost
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    simpa using hq.ne'
  have hlim : Tendsto (fun n : ℕ => chartCost p q 0 ((((q/p : ℝ)^n : ℝ) : ℂ)*z))
      atTop (nhds 0) := by
    have hc0 : chartCost p q 0 0 = 0 := by simp [chartCost]
    rw [← hc0]
    exact hc.tendsto.comp ht
  obtain ⟨N,hN⟩ := ((tendsto_order.mp hlim).2 ε hε).exists
  let v (j : ℕ) := (((q/p : ℝ)^(N-j) : ℝ) : ℂ)*z
  refine ⟨N,v,?_,?_,?_⟩
  · simp [v]
  · simpa [v] using hN
  · intro j hj
    have hNj : N-j = (N-(j+1))+1 := by omega
    have hz : v (j+1) = (p/q : ℝ)*v j := by
      dsimp [v]
      rw [hNj, pow_succ]
      push_cast
      have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
      have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
      field_simp [hp',hq']
    rw [hz]
    exact chart_cost_zero p q hq.ne' _

#print axioms chart_path_finite_target
end UnequalChart


section EqualArc

theorem equal_arc_total_small (q θ ε : ℝ) (hq : 0 ≤ q) (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ (N : ℝ)*q*(Real.sin (θ/(N : ℝ)))^2 < ε := by
  obtain ⟨N,hN⟩ := exists_nat_gt (max 1 (q*θ^2/ε))
  have hNR : (0:ℝ) < N := lt_trans zero_lt_one ((le_max_left _ _).trans_lt hN)
  have hN₀ : 0 < N := by exact_mod_cast hNR
  refine ⟨N,hN₀,?_⟩
  have hlt : q*θ^2/ε < N := (le_max_right _ _).trans_lt hN
  have hmul := (div_lt_iff₀ hε).mp hlt
  have hB : (N : ℝ)*q*(θ/(N : ℝ))^2 = q*θ^2/N := by
    field_simp [hNR.ne'] <;> ring
  calc
    _ ≤ (N : ℝ)*q*(θ/(N : ℝ))^2 :=
      mul_le_mul_of_nonneg_left Real.sin_sq_le_sq (mul_nonneg hNR.le hq)
    _ = q*θ^2/N := hB
    _ < ε := (div_lt_iff₀ hNR).mpr (by simpa [mul_comm] using hmul)

#print axioms equal_arc_total_small
end EqualArc


section ChartGeometry

noncomputable def chartRay (z : ℂ) : Fin 2 → ℂ :=
  ![z / (Real.sqrt (1+‖z‖^2) : ℂ), 1 / (Real.sqrt (1+‖z‖^2) : ℂ)]

noncomputable def chartPerp (z : ℂ) : Fin 2 → ℂ :=
  ![1 / (Real.sqrt (1+‖z‖^2) : ℂ), -star z / (Real.sqrt (1+‖z‖^2) : ℂ)]

theorem chart_measurement_overlap (p q : ℝ) (z v : ℂ) :
    (star (chartPerp v 0)*((p : ℂ)*chartRay z 0) +
      star (chartPerp v 1)*((q : ℂ)*chartRay z 1)) =
      ((p : ℂ)*z-(q : ℂ)*v) /
        ((Real.sqrt (1+‖z‖^2) : ℂ)*(Real.sqrt (1+‖v‖^2) : ℂ)) := by
  have hR (r : ℝ) : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
  simp only [chartPerp, chartRay, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, star_div₀, star_one, star_neg, star_star, hR]
  have hz : (Real.sqrt (1+‖z‖^2) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (show (0:ℝ) < 1+‖z‖^2 by positivity)).ne'
  have hv : (Real.sqrt (1+‖v‖^2) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (show (0:ℝ) < 1+‖v‖^2 by positivity)).ne'
  field_simp [hz,hv]
  ring

theorem chart_mass (p q : ℝ) (z : ℂ) :
    p*‖chartRay z 0‖^2+q*‖chartRay z 1‖^2 =
      (p*‖z‖^2+q)/(1+‖z‖^2) := by
  simp only [chartRay, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    div_pow, Real.sq_sqrt (by positivity : 0 ≤ 1+‖z‖^2), norm_one]
  ring

theorem chart_cost_of_measurement (p q : ℝ) (z v : ℂ)
    (hp : 0 ≤ p) (hq : 0 < q) :
    ‖star (chartPerp v 0)*((p : ℂ)*chartRay z 0) +
        star (chartPerp v 1)*((q : ℂ)*chartRay z 1)‖^2 /
      (p*‖chartRay z 0‖^2+q*‖chartRay z 1‖^2) = chartCost p q z v := by
  rw [chart_measurement_overlap, chart_mass, chartCost]
  simp only [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), div_pow, mul_pow,
    Real.sq_sqrt (by positivity : 0 ≤ 1+‖z‖^2),
    Real.sq_sqrt (by positivity : 0 ≤ 1+‖v‖^2)]
  have h0 : 0 < p*‖z‖^2+q := by positivity
  have hz : 0 < 1+‖z‖^2 := by positivity
  have hv : 0 < 1+‖v‖^2 := by positivity
  field_simp [h0.ne', hz.ne', hv.ne']
  <;> ring

#print axioms chart_cost_of_measurement
end ChartGeometry


section BoundaryRays
open Filter

/-- The last step to the missing affine ray e₀ has this exact cost. -/
theorem chart_cost_to_infinity (p q : ℝ) (z : ℂ)
    (hp : 0 ≤ p) (hq : 0 < q) :
    ‖(q : ℂ)*chartRay z 1‖^2 /
      (p*‖chartRay z 0‖^2+q*‖chartRay z 1‖^2) =
      q^2/(p*‖z‖^2+q) := by
  rw [chart_mass]
  simp only [chartRay, Matrix.cons_val_one, Matrix.cons_val_fin_one, norm_mul, norm_div,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq.le, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), norm_one, mul_pow, div_pow,
    Real.sq_sqrt (by positivity : 0 ≤ 1+‖z‖^2)]
  have h0 : 0 < p*‖z‖^2+q := by positivity
  have hz : 0 < 1+‖z‖^2 := by positivity
  field_simp [h0.ne', hz.ne']

theorem chart_infinity_cost_small (p q ε : ℝ) (hp : 0 < p) (hq : 0 < q) (hε : 0 < ε) :
    ∃ z : ℂ, q^2/(p*‖z‖^2+q) < ε := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun n : ℕ => p * (n : ℝ)^2 + q) atTop atTop := by
    apply tendsto_atTop_mono (f := fun n : ℕ => p*(n : ℝ)) (fun n => ?_) (ht.const_mul_atTop hp)
    have hnn : (n:ℝ) ≤ (n:ℝ)^2 := by
      cases n with
      | zero => simp
      | succ n => push_cast; nlinarith [sq_nonneg (n:ℝ)]
    exact (mul_le_mul_of_nonneg_left hnn hp.le).trans (le_add_of_nonneg_right hq.le)
  have h : Tendsto (fun n : ℕ => q^2 / (p * (n : ℝ)^2 + q)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hs
  obtain ⟨N,hN⟩ := ((tendsto_order.mp h).2 ε hε).exists
  have hnorm : ‖(N : ℂ)‖ = (N : ℝ) := by
    rw [← Complex.ofReal_natCast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact ⟨(N : ℂ), by rw [hnorm]; exact hN⟩

theorem equal_weight_rotation_overlap (q u v : ℝ) :
    q*(Real.cos u* (-Real.sin v) + Real.sin u*Real.cos v) =
      q*Real.sin (u-v) := by
  rw [Real.sin_sub]
  ring

#print axioms chart_cost_to_infinity
#print axioms chart_infinity_cost_small
#print axioms equal_weight_rotation_overlap
end BoundaryRays

end SingleCopyGisin
