module

public import PrivateFourPartyRouting
public import PrivateFourPartyHinge

@[expose] public section

namespace SingleCopyGisin.Svetlichny.PrivateFourParty
open scoped BigOperators Interval
open MeasureTheory Set
noncomputable section
variable {X Y A B : Type} [Fintype A] [Fintype B]

private theorem routedSlice_scale_cone (D : Response X A) (F : X → A → ℝ)
    (Q U : Response Y B) (G : Y → B → Bool) (w : ℝ) (hw : 0 ≤ w)
    (hF : ∀ x a, 0 ≤ F x a) (hFT : ∀ x, ∑ a, F x a ≤ 1) :
    InCone (fun x y a b => w * routedSlice D F Q U G x y a b) := by
  let R : Response X A := ⟨fill D F,fill_nonneg D hF hFT,fill_total D F⟩
  refine cone_of_sum (L := Bool) (fun _ => w) (fun _ => hw)
    (fun l => if l then R else D) (routedRight Q U G) ?_
  intro x y a b
  simp [routedSlice,R,mul_add,mul_assoc,add_comm]

private theorem continuous_sum_of_continuous (F : ℝ → X → A → ℝ)
    (hc : ∀ x a, Continuous (fun t => F t x a)) (x : X) :
    Continuous (fun t => ∑ a, F t x a) :=
  continuous_finsetSum _ fun a _ => hc x a

/-- On an interval without a threshold crossing, replace continuous amplitudes
by their exact averages. This performs the continuous shared-label mixing
with finitely many local responses and no closure/limiting assumption. -/
theorem integrated_slice_cone (D : Response X A) (F : ℝ → X → A → ℝ)
    (Q U : Response Y B) (G : ℝ → Y → B → Bool) (G₀ : Y → B → Bool)
    (l r : ℝ) (hlr : l ≤ r)
    (hc : ∀ x a, Continuous (fun t => F t x a))
    (hF : ∀ t ∈ Icc l r, ∀ x a, 0 ≤ F t x a)
    (hFT : ∀ t ∈ Icc l r, ∀ x, ∑ a, F t x a ≤ 1)
    (hG : ∀ t ∈ Ioo l r, G t = G₀) :
    InCone (fun x y a b => ∫ t in l..r, routedSlice D (F t) Q U (G t) x y a b) := by
  rcases hlr.eq_or_lt with rfl | hlr
  · simp only [intervalIntegral.integral_same]
    change InCone (0 : Table X Y A B)
    exact cone_zero
  let f := fun x a => (∫ t in l..r, F t x a)/(r-l)
  have hw : 0 < r-l := sub_pos.mpr hlr
  have hf (x : X) (a : A) : 0 ≤ f x a :=
    div_nonneg (intervalIntegral.integral_nonneg hlr.le (fun t ht => hF t ht x a)) hw.le
  have ht (x : X) : ∑ a, f x a ≤ 1 := by
    dsimp [f]
    rw [← Finset.sum_div, ← intervalIntegral.integral_finsetSum
      (fun i _ => (hc x i).intervalIntegrable l r), div_le_iff₀ hw,one_mul]
    have hm := intervalIntegral.integral_mono_on (μ := volume) hlr.le
      (continuous_sum_of_continuous F hc x |>.intervalIntegrable l r)
      (continuous_const.intervalIntegrable l r)
      (fun t h => hFT t h x)
    simpa [intervalIntegral.integral_const] using hm
  have hbase := routedSlice_scale_cone D f Q U G₀ (r-l) hw.le hf ht
  have hreplace (x : X) (y : Y) (a : A) (b : B) :
      (∫ t in l..r, routedSlice D (F t) Q U (G t) x y a b) =
      (r-l) * routedSlice D f Q U G₀ x y a b := by
    rw [intervalIntegral.integral_congr_Ioo_of_le hlr.le (g :=
      fun t => routedSlice D (F t) Q U G₀ x y a b) (fun t ht => by rw [hG t ht])]
    let q₀ := (routedRight Q U G₀ false).prob y b
    let q₁ := (routedRight Q U G₀ true).prob y b
    let d := D.prob x a
    change (∫ t in l..r, d*q₀ + (F t x a + (1 - ∑ c, F t x c)*d)*q₁) =
      (r-l)*(d*q₀+(f x a+(1-∑ c, f x c)*d)*q₁)
    have hsum := continuous_sum_of_continuous F hc x
    have hterm : Continuous (fun t => F t x a + (1 - ∑ c, F t x c)*d) :=
      (hc x a).add ((continuous_const.sub hsum).mul continuous_const)
    have h₀ : IntervalIntegrable (fun _ : ℝ => d*q₀) volume l r :=
      continuous_const.intervalIntegrable _ _
    have h₁ : IntervalIntegrable
        (fun t => (F t x a + (1 - ∑ c, F t x c)*d)*q₁) volume l r :=
      (hterm.mul continuous_const).intervalIntegrable _ _
    have h₂ : IntervalIntegrable (fun t => (1 - ∑ c, F t x c)*d) volume l r :=
      ((continuous_const.sub hsum).mul continuous_const).intervalIntegrable _ _
    have hs₁ : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume l r :=
      continuous_const.intervalIntegrable _ _
    have hs₂ : IntervalIntegrable (fun t => ∑ c, F t x c) volume l r :=
      hsum.intervalIntegrable _ _
    rw [intervalIntegral.integral_add h₀ h₁,intervalIntegral.integral_const,
      intervalIntegral.integral_mul_const,
      intervalIntegral.integral_add (hc x a |>.intervalIntegrable _ _) h₂,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_sub hs₁ hs₂,
      intervalIntegral.integral_const, intervalIntegral.integral_finsetSum
        (fun c _ => (hc x c).intervalIntegrable l r)]
    simp only [f,smul_eq_mul, mul_one, ← Finset.sum_div]
    field_simp
  exact (funext fun x => funext fun y => funext fun a => funext (hreplace x y a)) ▸ hbase

end
end SingleCopyGisin.Svetlichny.PrivateFourParty
