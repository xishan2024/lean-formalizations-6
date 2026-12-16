module

public import PrivateFourPartyCapProtocol

@[expose] public section

namespace SingleCopyGisin.Svetlichny.PrivateFourParty
open scoped BigOperators Interval
noncomputable section
variable {X Y A B : Type} [Fintype A] [Fintype B]

def capDiskMass (M : X → Ensemble A) (sel : X → A → Bool) (d : Bool)
    (W : SignedWindow) (x : X) (a : A) :=
  ∑ e : Axis, 2*integratedA (amplitudeFor M sel d e) (axisLow W e) (axisHigh W e) x a

def capDiskMoment (M : X → Ensemble A) (sel : X → A → Bool) (d : Bool)
    (W : SignedWindow) (z m : Vec) (x : X) (a : A) :=
  if sel x a = d then (M x).p a *
    (W.amplitude ((M x).t a) z + kernel ((M x).t a) m - kernel ((M x).t a) z) else 0

def capAlternative (M : X → Ensemble A) (D : Response X A)
    (sel : X → A → Bool) (d : Bool) (W : SignedWindow) (z m : Vec) (x : X) (a : A) :=
  capDiskMass M sel d W x a - capDiskMoment M sel d W z m x a +
    D.prob x a * (axisWidth W - (∑ c, capDiskMass M sel d W x c) +
      ∑ c, capDiskMoment M sel d W z m x c)

def capPrimary (M : X → Ensemble A) (D : Response X A) (W : SignedWindow)
    (z : Vec) (x : X) (a : A) :=
  (M x).p a * (kernel ((M x).t a) z - W.amplitude ((M x).t a) z) -
    D.prob x a * (2*axisWidth W - ∑ c, (M x).p c * W.amplitude ((M x).t c) z)

theorem capAlternative_total (M : X → Ensemble A) (D : Response X A)
    (sel : X → A → Bool) (d : Bool) (W : SignedWindow) (z m : Vec) (x : X) :
    ∑ a, capAlternative M D sel d W z m x a = axisWidth W := by
  simp only [capAlternative,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,
    D.total,one_mul]
  ring

theorem capPrimary_total (M : X → Ensemble A) (D : Response X A) (W : SignedWindow)
    (z : Vec) (x : X) :
    ∑ a, capPrimary M D W z x a = 1 - 2*axisWidth W := by
  simp only [capPrimary,mul_sub,Finset.sum_sub_distrib,mean_kernel,← Finset.sum_mul,
    D.total,one_mul]
  ring

private theorem amplitudeFor_continuous (M : X → Ensemble A) (sel : X → A → Bool)
    (d : Bool) (e : Axis) (x : X) (a : A) :
    Continuous (fun s => amplitudeFor M sel d e s x a) := by
  unfold amplitudeFor
  split
  · unfold hinge
    fun_prop
  · exact continuous_const

private theorem capDisk_J (M : X → Ensemble A) (sel : X → A → Bool) (d : Bool)
    (W : SignedWindow) (v : Y → B → Vec) (x : X) (y : Y) (a : A) (b : B) :
    ∑ e : Axis, 2*integratedJ (amplitudeFor M sel d e) (capGate v e)
      (axisLow W e) (axisHigh W e) x y a b =
      if sel x a = d then (M x).p a * W.amplitude ((M x).t a) (v y b) else 0 := by
  by_cases h : sel x a = d
  · simp only [amplitudeFor_integratedJ,h,ite_true]
    rw [← W.sum_axis_amplitude,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    ring
  · simp [amplitudeFor_integratedJ,h]

theorem capRouted_decompose (M : X → Ensemble A) (D : Response X A) (Q : Response Y B)
    (U : Bool → Response Y B) (sel : X → A → Bool) (W : SignedWindow)
    (v : Y → B → Vec) (z m : Vec) (hz : dot z z = 1)
    (hv : ∀ y b, dot (v y b) (v y b) = 1) (hWz : W.covers z)
    (hWv : ∀ y b, W.covers (v y b)) (hm : ∀ y, capMean Q v y = m)
    (x : X) (y : Y) (a : A) (b : B) :
    capRouted M D Q U sel W v x y a b =
      Q.prob y b * ((M x).p a * kernel ((M x).t a) (v y b) - capPrimary M D W z x a) +
      ∑ d : Bool, (U d).prob y b * capAlternative M D sel d W z m x a := by
  let J := fun d c => if sel x c = d then (M x).p c * W.amplitude ((M x).t c) (v y b) else 0
  have hd (d : Bool) :
      (∑ e : Axis, 2 * ∫ s in axisLow W e..axisHigh W e,
        routedSlice D (amplitudeFor M sel d e s) Q (U d) (thresholdBits (capGate v e) s) x y a b) =
      Q.prob y b * (J d a + D.prob x a * (axisWidth W - ∑ j, J d j)) +
      (U d).prob y b * capAlternative M D sel d W z m x a := by
    let S : (Axis → ℝ) → ℝ := fun f => ∑ e, 2*f e
    have S_add (f g : Axis → ℝ) : S (fun e => f e+g e) = S f+S g := by
      simp only [S,mul_add,Finset.sum_add_distrib]
    have S_sub (f g : Axis → ℝ) : S (fun e => f e-g e) = S f-S g := by
      simp only [S,mul_sub,Finset.sum_sub_distrib]
    have S_mul (q : ℝ) (f : Axis → ℝ) : S (fun e => q*f e) = q*S f := by
      simp only [S,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      ring
    have S_sum (f : Axis → A → ℝ) : S (fun e => ∑ c, f e c) =
        ∑ c, S (fun e => f e c) := by
      simp only [S,Finset.mul_sum]
      exact Finset.sum_comm
    let L := fun e => axisHigh W e - axisLow W e
    let J₀ := fun e c => integratedJ (amplitudeFor M sel d e) (capGate v e)
      (axisLow W e) (axisHigh W e) x y c b
    let A₀ := fun e c => integratedA (amplitudeFor M sel d e) (axisLow W e) (axisHigh W e) x c
    let H₀ := fun e c => integratedMeanJ (amplitudeFor M sel d e) (capGate v e) Q
      (axisLow W e) (axisHigh W e) x y c
    have hshape :
        (∑ e : Axis, 2 * ∫ s in axisLow W e..axisHigh W e,
          routedSlice D (amplitudeFor M sel d e s) Q (U d)
            (thresholdBits (capGate v e) s) x y a b) =
          S (fun e => Q.prob y b * (J₀ e a + D.prob x a * (L e - ∑ c, J₀ e c)) +
          (U d).prob y b * (A₀ e a + D.prob x a * (L e - ∑ c, A₀ e c) -
            H₀ e a + D.prob x a * ∑ c, H₀ e c)) := by
      unfold S
      apply Finset.sum_congr rfl
      intro e _
      congr 1
      exact integrated_A5 D _ (amplitudeFor_continuous M sel d e) Q (U d) (capGate v e)
        (axisLow W e) (axisHigh W e) x y a b
    rw [hshape]
    simp only [S_add,S_sub,S_mul,S_sum]
    have hJ c : S (fun e => J₀ e c) = J d c := capDisk_J M sel d W v x y c b
    have hH c : S (fun e => H₀ e c) = capDiskMoment M sel d W z m x c :=
      cap_disk_J_integrated_independent M Q sel d W v z m hz hv hWz hWv hm x c y
    have hA c : S (fun e => A₀ e c) = capDiskMass M sel d W x c := rfl
    have hL : S L = axisWidth W := rfl
    simp only [hJ,hH,hA,hL,capAlternative]
    ring

  unfold capRouted
  simp_rw [hd]
  rw [Finset.sum_add_distrib]
  congr 1
  rw [← Finset.mul_sum]
  congr 1
  have hJ (c : A) : J false c + J true c = (M x).p c * W.amplitude ((M x).t c) (v y b) := by
    dsimp [J]
    cases sel x c <;> simp
  have hDiff (c : A) : W.amplitude ((M x).t c) (v y b) -
      W.amplitude ((M x).t c) z =
      kernel ((M x).t c) (v y b) - kernel ((M x).t c) z :=
    W.amplitude_difference _ _ _ ((M x).unit c) (hv y b) hz (hWv y b) hWz
  have hconst :
      ∑ c, (M x).p c * W.amplitude ((M x).t c) (v y b) =
      ∑ c, (M x).p c * W.amplitude ((M x).t c) z := by
    rw [← sub_eq_zero,← Finset.sum_sub_distrib]
    simp_rw [← mul_sub,hDiff]
    simp [mul_sub,Finset.sum_sub_distrib,mean_kernel]
  simp only [Fintype.sum_bool]
  unfold capPrimary
  have hpair : (∑ c, J true c) + (∑ c, J false c) =
      ∑ c, (M x).p c * W.amplitude ((M x).t c) z := by
    rw [add_comm,← Finset.sum_add_distrib]
    simp only [hJ,hconst]
  linear_combination hJ a + D.prob x a * (-hpair) +
    (M x).p a * hDiff a

end
end SingleCopyGisin.Svetlichny.PrivateFourParty
