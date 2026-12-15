module

public import GHZMeasurement

@[expose] public section

namespace SingleCopyGisin

noncomputable def ghzPath (x : ℝ × ℝ) (N k : ℝ) : ℝ × ℝ :=
  ghzRotate x ((ghzUnit N k).1,-(ghzUnit N k).2)

theorem ghz_path_norm {N : ℝ} (hN : 0 < N) (x : ℝ × ℝ) (hx : x.1^2+x.2^2=1) (k : ℝ) :
    (ghzPath x N k).1^2 + (ghzPath x N k).2^2 = 1 := by
  unfold ghzPath
  rw [ghz_rotate_norm _ _ hx]
  simpa using ghz_unit_norm hN k

theorem ghz_path_left {N : ℝ} (hN : 0 < N) (x : ℝ × ℝ) :
    ghzPath x N 0 = x := by
  unfold ghzPath
  rw [(ghz_unit_endpoints hN).1]
  simpa using ghz_rotate_first x

theorem ghz_path_right_perp {N : ℝ} (hN : 0 < N) (x : ℝ × ℝ) :
    ghzPerp (ghzPath x N N) = x := by
  unfold ghzPath
  rw [(ghz_unit_endpoints hN).2]
  ext <;> simp [ghzPerp,ghzRotate]

theorem ghz_path_det_sq {N : ℝ} (x : ℝ × ℝ) (hx : x.1^2+x.2^2=1) (k : ℝ) :
    (ghzDet (ghzPath x N k) (ghzPath x N (k+1)))^2 =
      (ghzDet (ghzUnit N k) (ghzUnit N (k+1)))^2 := by
  unfold ghzPath
  rw [ghz_rotate_det _ _ _ hx]
  unfold ghzDet
  dsimp
  ring

noncomputable def ghzPhase (a b : ℂ) (z : Fin 2) : ℂ :=
  if z = 0 then a / (‖a‖ : ℂ) else b / (‖b‖ : ℂ)

theorem ghz_phase_norm (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (z : Fin 2) :
    ‖ghzPhase a b z‖^2 = 1 := by
  have h₀ : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have h₁ : 0 < ‖b‖ := norm_pos_iff.mpr hb
  by_cases h : z = 0 <;>
    simp [ghzPhase,h,norm_div,Complex.norm_real,abs_of_pos h₀,abs_of_pos h₁,h₀.ne',h₁.ne']

open scoped BigOperators
theorem ghz_pair_center_marginal (a b : ℂ)
    (ha : a ≠ 0) (hb : b ≠ 0) (he : ‖a‖ = ‖b‖)
    (x : ℝ × ℝ) (hx : x.1^2+x.2^2=1) :
    (∑ l : Fin 2, ‖ghzPairAmp a b (ghzMatched a b (ghzCol x l)) x‖^2) = ‖a‖^2 := by
  simp only [Fin.sum_univ_two,ghzCol]
  norm_num
  rw [ghz_matched_pair_zero a b ha hb he x,ghz_matched_pair_amp a b ha hb he]
  have h : x.1*x.1+x.2*x.2 = 1 := by nlinarith [hx]
  simp [h,Complex.norm_real,abs_of_nonneg (norm_nonneg a)]

#print axioms ghz_path_det_sq
#print axioms ghz_phase_norm
#print axioms ghz_pair_center_marginal
end SingleCopyGisin

