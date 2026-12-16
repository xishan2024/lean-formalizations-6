module

public import PrivateFourPartyCoefficients
public import PrivateFourPartyWindows
public import PrivateFourPartyMoments
public import PrivateFourPartyDisks

@[expose] public section

namespace SingleCopyGisin.Svetlichny.PrivateFourParty
open scoped BigOperators Interval
open Set MeasureTheory
noncomputable section
variable {X Y A B : Type} [Fintype A] [Fintype B]

abbrev Axis := Fin 3 × Bool

def signedComponent (e : Axis) (t : Vec) : ℝ := if e.2 then t e.1 else -t e.1

def axisLow (W : SignedWindow) (e : Axis) :=
  if e.2 then W.lowPlus e.1 else W.lowMinus e.1

def axisHigh (W : SignedWindow) (e : Axis) :=
  if e.2 then W.highPlus e.1 else W.highMinus e.1

def axisWidth (W : SignedWindow) := ∑ e : Axis, 2*(axisHigh W e - axisLow W e)

theorem axis_width (W : SignedWindow) (z : Vec) (hz : W.covers z) (e : Axis) :
    axisLow W e ≤ axisHigh W e := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hz e.1
  unfold axisLow axisHigh
  split
  · exact h₀.trans h₁
  · exact h₂.trans h₃

theorem signedComponent_le (t : Vec) (h : dot t t = 1) (e : Axis) :
    signedComponent e t ≤ 1 := by
  rcases abs_le.mp (unit_component_le _ h e.1) with ⟨h₀,h₁⟩
  unfold signedComponent
  split <;> linarith

def amplitudeFor (M : X → Ensemble A) (sel : X → A → Bool) (d : Bool)
    (e : Axis) (s : ℝ) (x : X) (a : A) :=
  if sel x a = d then (M x).p a * hinge (signedComponent e ((M x).t a)) s else 0

def capGate (v : Y → B → Vec) (e : Axis) (y : Y) (b : B) := -signedComponent e (v y b)

theorem gateBit_eq_gate (z s : ℝ) :
    gateBit (decide (-z < s)) = gate z s := by
  by_cases h : -z < s <;> simp [gateBit,gate,h]

omit [Fintype B] in
theorem amplitudeFor_integratedJ (M : X → Ensemble A) (sel : X → A → Bool) (d : Bool)
    (W : SignedWindow) (v : Y → B → Vec) (e : Axis) (x : X) (y : Y) (a : A) (b : B) :
    integratedJ (amplitudeFor M sel d e) (capGate v e)
      (axisLow W e) (axisHigh W e) x y a b =
      if sel x a = d then (M x).p a *
        layerWindow (signedComponent e ((M x).t a)) (signedComponent e (v y b))
          (axisLow W e) (axisHigh W e) else 0 := by
  by_cases h : sel x a = d
  · simp only [integratedJ,amplitudeFor,h,ite_true,capGate,thresholdBits,
      mul_assoc,intervalIntegral.integral_const_mul,layerWindow]
    congr 1
    apply intervalIntegral.integral_congr
    intro s _
    change hinge _ s * gateBit (decide (-signedComponent e (v y b) < s)) =
      hinge _ s * gate (signedComponent e (v y b)) s
    exact congrArg (fun u => hinge (signedComponent e ((M x).t a)) s * u)
      (gateBit_eq_gate (signedComponent e (v y b)) s)

  · simp [integratedJ,amplitudeFor,h]

theorem SignedWindow.sum_axis_amplitude (W : SignedWindow) (t z : Vec) :
    ∑ e : Axis, 2*layerWindow (signedComponent e t) (signedComponent e z)
      (axisLow W e) (axisHigh W e) = W.amplitude t z := by
  unfold Axis SignedWindow.amplitude
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  simp [signedComponent,axisLow,axisHigh]

def capRouted (M : X → Ensemble A) (D : Response X A) (Q : Response Y B)
    (U : Bool → Response Y B) (sel : X → A → Bool) (W : SignedWindow)
    (v : Y → B → Vec) : Table X Y A B :=
  fun x y a b => ∑ d : Bool, ∑ e : Axis, 2 *
    ∫ s in axisLow W e..axisHigh W e,
      routedSlice D (amplitudeFor M sel d e s) Q (U d) (thresholdBits (capGate v e) s) x y a b

theorem capRouted_cone [Fintype Y] (M : X → Ensemble A) (D : Response X A) (Q : Response Y B)
    (U : Bool → Response Y B) (sel : X → A → Bool) (W : SignedWindow)
    (v : Y → B → Vec) (z : Vec) (hz : W.covers z) :
    InCone (capRouted M D Q U sel W v) := by
  classical
  let R : Bool → Axis → Table X Y A B := fun d e x y a b =>
    ∫ s in axisLow W e..axisHigh W e,
      routedSlice D (amplitudeFor M sel d e s) Q (U d) (thresholdBits (capGate v e) s) x y a b
  have hcone (d : Bool) (e : Axis) : InCone (R d e) := by
    have hlo : -1 ≤ axisLow W e := by unfold axisLow; split <;> first
        | exact W.plusLow e.1 | exact W.minusLow e.1
    apply all_threshold_integral _ _ _ _ _ _ _ (axis_width W z hz e)
    · intro x a
      unfold amplitudeFor
      split
      · unfold hinge
        fun_prop
      · exact continuous_const
    · intro s _ x a
      unfold amplitudeFor hinge
      split
      · exact mul_nonneg ((M x).nonneg a) (by positivity)
      · rfl
    · intro s h x
      have hs : -1 ≤ s := hlo.trans h.1
      rw [← (M x).total]
      apply Finset.sum_le_sum
      intro a _
      unfold amplitudeFor
      split
      · have hg : hinge (signedComponent e ((M x).t a)) s ≤ 1 := by
          unfold hinge
          have he := signedComponent_le ((M x).t a) ((M x).unit a) e
          have hm : max (signedComponent e ((M x).t a)-s) 0 ≤ 2 :=
            max_le (by linarith) (by norm_num)
          linarith
        exact mul_le_of_le_one_right ((M x).nonneg a) hg
      · exact (M x).nonneg a
  have heq : capRouted M D Q U sel W v = ∑ d : Bool, ∑ e : Axis, (R d e + R d e) := by
    funext x y a b
    simp only [capRouted,Finset.sum_apply,Pi.add_apply,R,two_mul]
  rw [heq]
  exact cone_sum _ _ fun d _ => cone_sum _ _ fun e _ => (hcone d e).add (hcone d e)

/-- The average of all layer amplitudes assigned to one disk is
measurement-setting independent, not just the average for the whole cap. -/
theorem cap_disk_J_integrated_independent (M : X → Ensemble A) (Q : Response Y B)
    (sel : X → A → Bool) (d : Bool) (W : SignedWindow) (v : Y → B → Vec)
    (z m : Vec) (hz : dot z z = 1) (hv : ∀ y b, dot (v y b) (v y b) = 1)
    (hWz : W.covers z) (hWv : ∀ y b, W.covers (v y b))
    (hm : ∀ y, capMean Q v y = m) (x : X) (a : A) (y : Y) :
    (∑ e : Axis, 2*integratedMeanJ (amplitudeFor M sel d e) (capGate v e) Q
      (axisLow W e) (axisHigh W e) x y a) =
    if sel x a = d then (M x).p a *
      (W.amplitude ((M x).t a) z + kernel ((M x).t a) m-kernel ((M x).t a) z) else 0 := by
  by_cases hd : sel x a = d
  · simp only [hd,ite_true,integratedMeanJ, amplitudeFor_integratedJ]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have he (b : B) :
        (∑ e : Axis, 2 * (Q.prob y b *
          ((M x).p a * layerWindow (signedComponent e ((M x).t a)) (signedComponent e (v y b))
            (axisLow W e) (axisHigh W e)))) =
          Q.prob y b * (M x).p a * W.amplitude ((M x).t a) (v y b) := by
      rw [← W.sum_axis_amplitude,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      ring
    simp_rw [he]
    have hc (b : B) : W.amplitude ((M x).t a) (v y b) =
        W.amplitude ((M x).t a) z + kernel ((M x).t a) (v y b) - kernel ((M x).t a) z := by
      have h := W.amplitude_difference _ _ _ ((M x).unit a) (hv y b) hz (hWv y b) hWz
      linarith
    simp_rw [hc]
    simp only [mul_assoc,mul_left_comm (Q.prob _ _) ((M x).p _),← Finset.mul_sum,
      mul_add,mul_sub,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_mul,Q.total,
      capMean_kernel,hm,one_mul]
  · simp [hd,integratedMeanJ,amplitudeFor_integratedJ]

end
end SingleCopyGisin.Svetlichny.PrivateFourParty
