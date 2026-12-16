module

public import PrivateFourPartyLayers

@[expose] public section

namespace SingleCopyGisin.Svetlichny.PrivateFourParty
open scoped BigOperators Interval
open MeasureTheory Set
noncomputable section

def layerWindow (u v l r : ℝ) : ℝ := ∫ s in l..r, hinge u s * gate v s

/-- Replacing the full integration interval by just the gate-variation
window leaves its difference between two cap directions unchanged. -/
theorem layerWindow_difference (u v z l r : ℝ) (hl : -1 ≤ l) (hr : r ≤ 1)
    (hvl : l ≤ -v) (hvr : -v ≤ r) (hzl : l ≤ -z) (hzr : -z ≤ r) :
    layerWindow u v l r - layerWindow u z l r =
      layerWindow u v (-1) 1 - layerWindow u z (-1) 1 := by
  have hl' (k : ℝ) (hk : l ≤ -k) : layerWindow u k (-1) l = 0 := by
    unfold layerWindow
    calc
      _ = ∫ _ : ℝ in (-1 : ℝ)..l, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hl]
        intro s hs
        simp [gate,not_lt.mpr (hs.2.trans hk)]
      _ = _ := by simp
  have hr' (k : ℝ) (hk : -k ≤ r) :
      layerWindow u k r 1 = ∫ s in r..1, hinge u s := by
    unfold layerWindow
    apply intervalIntegral.integral_congr_Ioo_of_le hr
    intro s hs
    simp [gate,hk.trans_lt hs.1]
  have hadd (k : ℝ) :
      layerWindow u k (-1) 1 =
      layerWindow u k (-1) l + layerWindow u k l r + layerWindow u k r 1 := by
    unfold layerWindow
    rw [intervalIntegral.integral_add_adjacent_intervals
      (hinge_gate_integrable u k (-1) l) (hinge_gate_integrable u k l r),
      intervalIntegral.integral_add_adjacent_intervals
      (hinge_gate_integrable u k (-1) r) (hinge_gate_integrable u k r 1)]
  rw [hadd v,hadd z,hl' v hvl,hl' z hzl,hr' v hvr,hr' z hzr]
  ring

/-- Width bound on every layer inside the physical threshold interval. -/
theorem layerWindow_le (u v l r : ℝ) (hu : u ≤ 1) (hl : -1 ≤ l) (hlr : l ≤ r) :
    layerWindow u v l r ≤ r-l := by
  unfold layerWindow
  have H := intervalIntegral.integral_mono_on (μ := volume) hlr
    (hinge_gate_integrable u v l r)
    (show IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume l r from
      continuous_const.intervalIntegrable _ _) ?_
  · simpa [intervalIntegral.integral_const] using H
  · intro s hs
    have hs' : -1 ≤ s := hl.trans hs.1
    have q : max (u-s) 0 ≤ 2 := max_le (by linarith) (by norm_num)
    unfold gate hinge
    split
    · rw [mul_one]
      linarith only [q]
    · rw [mul_zero]
      exact zero_le_one

structure SignedWindow where
  lowPlus : Fin 3 → ℝ
  highPlus : Fin 3 → ℝ
  lowMinus : Fin 3 → ℝ
  highMinus : Fin 3 → ℝ
  plusLow : ∀ i, -1 ≤ lowPlus i
  plusHigh : ∀ i, highPlus i ≤ 1
  minusLow : ∀ i, -1 ≤ lowMinus i
  minusHigh : ∀ i, highMinus i ≤ 1

def SignedWindow.covers (W : SignedWindow) (v : Vec) : Prop :=
  ∀ i, W.lowPlus i ≤ -v i ∧ -v i ≤ W.highPlus i ∧
       W.lowMinus i ≤ v i ∧ v i ≤ W.highMinus i

def SignedWindow.amplitude (W : SignedWindow) (t v : Vec) : ℝ :=
  ∑ i : Fin 3,
    (2*layerWindow (t i) (v i) (W.lowPlus i) (W.highPlus i) +
     2*layerWindow (-t i) (-v i) (W.lowMinus i) (W.highMinus i))

theorem SignedWindow.amplitude_difference (W : SignedWindow) (t v z : Vec)
    (ht : dot t t = 1) (hv : dot v v = 1) (hz : dot z z = 1)
    (hWv : W.covers v) (hWz : W.covers z) :
    W.amplitude t v - W.amplitude t z = kernel t v - kernel t z := by
  rw [manuscript_A4 t v ht hv,manuscript_A4 t z ht hz, SignedWindow.amplitude,
    SignedWindow.amplitude,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨hl₁,hr₁,hl₂,hr₂⟩ := hWv i
  obtain ⟨hl₃,hr₃,hl₄,hr₄⟩ := hWz i
  have h₁ := layerWindow_difference (t i) (v i) (z i) _ _ (W.plusLow i) (W.plusHigh i)
    hl₁ hr₁ hl₃ hr₃
  have h₂ := layerWindow_difference (-t i) (-v i) (-z i) _ _ (W.minusLow i) (W.minusHigh i)
    (by simpa using hl₂) (by simpa using hr₂) (by simpa using hl₄) (by simpa using hr₄)
  unfold layerWindow at *
  linear_combination 2*h₁ + 2*h₂

end
end SingleCopyGisin.Svetlichny.PrivateFourParty
