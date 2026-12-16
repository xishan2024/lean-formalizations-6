module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

namespace SingleCopyGisin.Svetlichny.PrivateFourParty
open scoped BigOperators Interval
open Set MeasureTheory
noncomputable section

/-- The manuscript's layer amplitude, including the factor 1/2 in (A4). -/
def hinge (u s : ℝ) : ℝ := max (u - s) 0 / 2

/-- The manuscript's strict layer threshold, which is zero at the boundary. -/
def gate (v s : ℝ) : ℝ := if -v < s then 1 else 0

theorem hinge_gate_integrable (u v l r : ℝ) :
    IntervalIntegrable (fun s => hinge u s * gate v s) volume l r := by
  have hc : Continuous (hinge u) := by unfold hinge; fun_prop
  have hi (a b : ℝ) : IntervalIntegrable (hinge u) volume a b := hc.intervalIntegrable _ _
  have he : (fun s => hinge u s * gate v s) = (Set.Ioi (-v)).indicator (hinge u) := by
    funext s
    by_cases hs : -v < s <;> simp [gate,Set.indicator,hs]
  rw [he]
  exact ⟨(hi l r).1.indicator measurableSet_Ioi, (hi l r).2.indicator measurableSet_Ioi⟩

theorem integral_gate_hinge (u v : ℝ) (hu : u ≤ 1) (hv : -1 ≤ v) (hv' : v ≤ 1) :
    (∫ s in (-1 : ℝ)..1, hinge u s * gate v s) = (max (u+v) 0)^2 / 4 := by
  have hlo : (-1 : ℝ) ≤ -v := by linarith
  have hhi : -v ≤ 1 := by linarith
  have hc : Continuous (hinge u) := by unfold hinge; fun_prop
  have hi (a b : ℝ) : IntervalIntegrable (hinge u) volume a b := hc.intervalIntegrable _ _
  have hcut :
      (∫ s in (-1 : ℝ)..(-v), hinge u s * gate v s) = 0 := by
    calc
      _ = ∫ _ : ℝ in (-1 : ℝ)..(-v), (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        rw [Set.uIcc_of_le hlo]
        intro s hs
        simp [gate,not_lt.mpr hs.2]
      _ = 0 := by simp
  have htop :
      (∫ s in (-v)..1, hinge u s * gate v s) = ∫ s in (-v)..1, hinge u s := by
    apply intervalIntegral.integral_congr_Ioo_of_le hhi
    intro s hs
    simp [gate,hs.1]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hinge_gate_integrable u v (-1) (-v)) (hinge_gate_integrable u v (-v) 1),hcut,zero_add,htop]
  rcases le_total u (-v) with h|h
  · have hm' : max (u+v) 0 = 0 := max_eq_right (by linarith)
    rw [hm']
    calc
      _ = ∫ _ : ℝ in (-v)..1, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        rw [Set.uIcc_of_le hhi]
        intro s hs
        simp [hinge,max_eq_right (sub_nonpos.mpr (h.trans hs.1))]
      _ = _ := by simp
  · have hz : (∫ s in u..1, hinge u s) = 0 := by
      calc
        _ = ∫ _ : ℝ in u..1, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          rw [Set.uIcc_of_le hu]
          intro s hs
          simp [hinge,max_eq_right (sub_nonpos.mpr hs.1)]
        _ = 0 := by simp
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-v) u) (hi u 1),hz,add_zero]
    have he :
        (∫ s in (-v)..u, hinge u s) = ∫ s in (-v)..u, (u-s)/2 := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le h]
      intro s hs
      simp [hinge,max_eq_left (sub_nonneg.mpr hs.2)]
    have hcst : IntervalIntegrable (fun _ : ℝ => u) volume (-v) u :=
      continuous_const.intervalIntegrable _ _
    have hid : IntervalIntegrable (fun x : ℝ => x) volume (-v) u :=
      continuous_id.intervalIntegrable _ _
    have hsub := intervalIntegral.integral_sub hcst hid
    rw [he,intervalIntegral.integral_div,hsub,intervalIntegral.integral_const,
      integral_id, max_eq_left (by linarith : 0 ≤ u+v)]
    simp only [smul_eq_mul]
    ring

end
end SingleCopyGisin.Svetlichny.PrivateFourParty
