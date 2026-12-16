module

public import PrivateFourPartyCapDecompose

@[expose] public section

namespace SingleCopyGisin.Svetlichny.PrivateFourParty
open scoped BigOperators Interval
open Set MeasureTheory Sphere
noncomputable section
variable {X Y A B : Type} [Fintype A] [Fintype B]

theorem layerWindow_nonnegative (u v l r : ℝ) (h : l ≤ r) :
    0 ≤ layerWindow u v l r := by
  apply intervalIntegral.integral_nonneg_of_forall h
  intro s
  apply mul_nonneg (by unfold hinge; positivity)
  unfold gate
  split <;> norm_num

theorem layerWindow_full_le (u v l r : ℝ) (hl : -1 ≤ l) (_hlr : l ≤ r) (hr : r ≤ 1) :
    layerWindow u v l r ≤ layerWindow u v (-1) 1 := by
  have hh :
      layerWindow u v (-1) l + layerWindow u v l r + layerWindow u v r 1 =
      layerWindow u v (-1) 1 := by
    unfold layerWindow
    rw [intervalIntegral.integral_add_adjacent_intervals
      (hinge_gate_integrable u v (-1) l) (hinge_gate_integrable u v l r),
      intervalIntegral.integral_add_adjacent_intervals
      (hinge_gate_integrable u v (-1) r) (hinge_gate_integrable u v r 1)]
  linarith [layerWindow_nonnegative u v (-1) l hl,layerWindow_nonnegative u v r 1 hr]

theorem SignedWindow.amplitude_bounds (W : SignedWindow) (t z : Sphere) (hW : W.covers z.val) :
    0 ≤ W.amplitude t.val z.val ∧ W.amplitude t.val z.val ≤ kernel t.val z.val ∧
      W.amplitude t.val z.val ≤ axisWidth W := by
  have hl (e : Axis) : -1 ≤ axisLow W e := by unfold axisLow; split <;>
    first | exact W.plusLow e.1 | exact W.minusLow e.1
  have hr (e : Axis) : axisHigh W e ≤ 1 := by unfold axisHigh; split <;>
    first | exact W.plusHigh e.1 | exact W.minusHigh e.1
  have hw (e : Axis) := axis_width W z.val hW e
  rw [← W.sum_axis_amplitude]
  refine ⟨Finset.sum_nonneg fun e _ => mul_nonneg (by norm_num)
    (layerWindow_nonnegative _ _ _ _ (hw e)),?_,?_⟩
  · let F := fun e : Axis => 2*layerWindow (signedComponent e t.val) (signedComponent e z.val) (-1) 1
    have he : ∑ e, F e = kernel t.val z.val := by
      rw [Fintype.sum_prod_type,manuscript_A4 _ _ t.property z.property]
      apply Finset.sum_congr rfl
      intro i _
      simp [F,signedComponent,layerWindow]
    rw [← he]
    exact Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left
      (layerWindow_full_le _ _ _ _ (hl e) (hw e) (hr e)) (by norm_num)
  · exact Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left
      (layerWindow_le _ _ _ _ (signedComponent_le _ t.property e) (hl e) (hw e)) (by norm_num)

theorem capDiskMass_bound (M : X → Ensemble A) (sel : X → A → Bool) (d : Bool)
    (W : SignedWindow) (z : Vec) (hW : W.covers z) (x : X) (a : A) :
    0 ≤ capDiskMass M sel d W x a ∧
      capDiskMass M sel d W x a ≤ (M x).p a * axisWidth W := by
  have hb (e : Axis) (s : ℝ) (hs : s ∈ Icc (axisLow W e) (axisHigh W e)) :
      0 ≤ amplitudeFor M sel d e s x a ∧ amplitudeFor M sel d e s x a ≤ (M x).p a := by
    have hl : -1 ≤ axisLow W e := by unfold axisLow; split <;>
      first | exact W.plusLow e.1 | exact W.minusLow e.1
    have hs' := hl.trans hs.1
    have ht := signedComponent_le _ ((M x).unit a) e
    have hh : hinge (signedComponent e ((M x).t a)) s ≤ 1 := by
      unfold hinge
      have hg : max (signedComponent e ((M x).t a)-s) 0 ≤ 2 := max_le (by linarith) (by norm_num)
      linarith
    unfold amplitudeFor
    split
    · exact ⟨mul_nonneg ((M x).nonneg a) (by unfold hinge; positivity),
        mul_le_of_le_one_right ((M x).nonneg a) hh⟩
    · exact ⟨le_rfl,(M x).nonneg a⟩
  have hcont (e : Axis) : Continuous (fun s => amplitudeFor M sel d e s x a) := by
    unfold amplitudeFor
    split
    · unfold hinge
      fun_prop
    · exact continuous_const
  unfold capDiskMass axisWidth
  constructor
  · exact Finset.sum_nonneg fun e _ => mul_nonneg (by norm_num)
      (intervalIntegral.integral_nonneg (axis_width W z hW e) (fun s hs => (hb e s hs).1))
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e _
    have hh := intervalIntegral.integral_mono_on (μ := volume) (axis_width W z hW e)
      ((hcont e).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
      (fun s hs => (hb e s hs).2)
    rw [intervalIntegral.integral_const,smul_eq_mul] at hh
    unfold integratedA
    nlinarith

theorem capDiskMoment_le_capDiskMass (M : X → Ensemble A) (Q : Response Y B)
    (sel : X → A → Bool) (d : Bool) (W : SignedWindow) (v : Y → B → Vec)
    (z m : Vec) (hz : dot z z = 1) (hv : ∀ y b, dot (v y b) (v y b) = 1)
    (hWz : W.covers z) (hWv : ∀ y b, W.covers (v y b))
    (hm : ∀ y, capMean Q v y = m) (x : X) (a : A) (y : Y) :
    0 ≤ capDiskMoment M sel d W z m x a ∧
    capDiskMoment M sel d W z m x a ≤ capDiskMass M sel d W x a := by
  have hf (e : Axis) (s : ℝ) : 0 ≤ amplitudeFor M sel d e s x a := by
    unfold amplitudeFor
    split
    · exact mul_nonneg ((M x).nonneg a) (by unfold hinge; positivity)
    · rfl
  have hcont (e : Axis) : Continuous (fun s => amplitudeFor M sel d e s x a) := by
    unfold amplitudeFor
    split
    · unfold hinge
      fun_prop
    · exact continuous_const
  have hh (e : Axis) (b : B) :
      0 ≤ integratedJ (amplitudeFor M sel d e) (capGate v e)
        (axisLow W e) (axisHigh W e) x y a b ∧
      integratedJ (amplitudeFor M sel d e) (capGate v e)
        (axisLow W e) (axisHigh W e) x y a b ≤
        integratedA (amplitudeFor M sel d e) (axisLow W e) (axisHigh W e) x a := by
    constructor
    · apply intervalIntegral.integral_nonneg_of_forall (axis_width W z hWz e)
      intro s
      unfold gateBit
      split <;> simp [hf]
    · apply intervalIntegral.integral_mono (μ := volume) (axis_width W z hWz e)
      · exact integratedJ_integrable _ (fun xx aa => by unfold amplitudeFor; split <;>
          first | (unfold hinge; fun_prop) | exact continuous_const) _ _ _ _ _ _ _
      · exact (hcont e).intervalIntegrable _ _
      · intro s
        change amplitudeFor M sel d e s x a * gateBit (thresholdBits (capGate v e) s y b) ≤
          amplitudeFor M sel d e s x a
        unfold gateBit
        split <;> simp [hf]
  change 0 ≤ (if sel x a = d then _ else _) ∧ (if sel x a = d then _ else _) ≤ _
  rw [← cap_disk_J_integrated_independent M Q sel d W v z m hz hv hWz hWv hm x a y]
  unfold capDiskMass integratedMeanJ
  constructor
  · exact Finset.sum_nonneg fun e _ => mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun b _ => mul_nonneg (Q.nonneg y b) (hh e b).1)
  · apply Finset.sum_le_sum
    intro e _
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    calc
      _ ≤ ∑ b, Q.prob y b * integratedA (amplitudeFor M sel d e) (axisLow W e) (axisHigh W e) x a :=
        Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hh e b).2 (Q.nonneg y b)
      _ = _ := by rw [← Finset.sum_mul,Q.total,one_mul]

theorem capAlternative_bounds (M : X → Ensemble A) (D : Response X A) (Q : Response Y B)
    (sel : X → A → Bool) (d : Bool) (W : SignedWindow) (v : Y → B → Vec)
    (z m : Vec) (hz : dot z z = 1) (hv : ∀ y b, dot (v y b) (v y b) = 1)
    (hWz : W.covers z) (hWv : ∀ y b, W.covers (v y b))
    (hm : ∀ y, capMean Q v y = m) (x : X) (a : A) (y : Y) :
    0 ≤ capAlternative M D sel d W z m x a ∧
      capAlternative M D sel d W z m x a ≤ ((M x).p a + D.prob x a)*axisWidth W ∧
      (sel x a ≠ d → D.prob x a = 0 → capAlternative M D sel d W z m x a = 0) := by
  let F := fun c => capDiskMass M sel d W x c - capDiskMoment M sel d W z m x c
  have hf (c : A) : 0 ≤ F c ∧ F c ≤ (M x).p c * axisWidth W := by
    have hh := capDiskMoment_le_capDiskMass M Q sel d W v z m hz hv hWz hWv hm x c y
    have hk := (capDiskMass_bound M sel d W z hWz x c).2
    dsimp [F]
    constructor <;> linarith [hh.1,hh.2]
  have he : capAlternative M D sel d W z m x a = F a +
      D.prob x a*(axisWidth W - ∑ c, F c) := by
    simp only [capAlternative,F,Finset.sum_sub_distrib]
    ring
  have hw₀ : 0 ≤ ∑ c, F c := Finset.sum_nonneg fun c _ => (hf c).1
  have hw₁ : ∑ c, F c ≤ axisWidth W := by
    calc
      _ ≤ ∑ c, (M x).p c * axisWidth W := Finset.sum_le_sum fun c _ => (hf c).2
      _ = _ := by rw [← Finset.sum_mul,(M x).total,one_mul]
  rw [he]
  refine ⟨add_nonneg (hf a).1 (mul_nonneg (D.nonneg x a) (sub_nonneg.mpr hw₁)),?_,?_⟩
  · rw [add_mul]
    exact add_le_add (hf a).2 (mul_le_mul_of_nonneg_left (sub_le_self _ hw₀) (D.nonneg x a))
  · intro hh hd
    simp [F,capDiskMass,capDiskMoment,amplitudeFor,integratedA,hh,hd]

end
end SingleCopyGisin.Svetlichny.PrivateFourParty
