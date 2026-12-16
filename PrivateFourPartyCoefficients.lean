module

public import PrivateFourPartyFinite

@[expose] public section

namespace SingleCopyGisin.Svetlichny.PrivateFourParty
open scoped BigOperators Interval
open MeasureTheory Set
noncomputable section
variable {X Y A B : Type} [Fintype A] [Fintype B]

def integratedA (F : ℝ → X → A → ℝ) (l r : ℝ) (x : X) (a : A) :=
  ∫ s in l..r, F s x a

def integratedJ (F : ℝ → X → A → ℝ) (c : Y → B → ℝ) (l r : ℝ)
    (x : X) (y : Y) (a : A) (b : B) :=
  ∫ s in l..r, F s x a * gateBit (thresholdBits c s y b)

def integratedMeanJ (F : ℝ → X → A → ℝ) (c : Y → B → ℝ)
    (Q : Response Y B) (l r : ℝ) (x : X) (y : Y) (a : A) :=
  ∑ b, Q.prob y b * integratedJ F c l r x y a b

theorem gateBit_integrable (f : ℝ → ℝ) (hf : Continuous f)
    (c l r : ℝ) :
    IntervalIntegrable (fun s => f s * (if c < s then 1 else 0)) volume l r := by
  have he : (fun s => f s * (if c < s then 1 else 0)) = (Ioi c).indicator f := by
    funext s
    by_cases h : c < s <;> simp [Set.indicator,h]
  rw [he]
  have hi := hf.intervalIntegrable (μ := volume) l r
  exact ⟨hi.1.indicator measurableSet_Ioi,hi.2.indicator measurableSet_Ioi⟩

omit [Fintype A] [Fintype B] in
theorem integratedJ_integrable (F : ℝ → X → A → ℝ)
    (hc : ∀ x a, Continuous (fun s => F s x a)) (c : Y → B → ℝ)
    (l r : ℝ) (x : X) (y : Y) (a : A) (b : B) :
    IntervalIntegrable (fun s => F s x a * gateBit (thresholdBits c s y b)) volume l r := by
  simpa [gateBit,thresholdBits] using gateBit_integrable _ (hc x a) (c y b) l r

omit [Fintype A] in
private theorem integral_gate_a (F : ℝ → X → A → ℝ)
    (hc : ∀ x a, Continuous (fun s => F s x a)) (Q : Response Y B)
    (c : Y → B → ℝ) (l r : ℝ) (x : X) (y : Y) (a : A) :
    (∫ s in l..r, F s x a * gateMean Q (thresholdBits c s) y) =
      integratedMeanJ F c Q l r x y a := by
  have e (s : ℝ) : F s x a * gateMean Q (thresholdBits c s) y =
      ∑ b, Q.prob y b * (F s x a * gateBit (thresholdBits c s y b)) := by
    simp only [gateMean,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring
  simp_rw [e]
  rw [intervalIntegral.integral_finsetSum
    (fun b _ => (integratedJ_integrable F hc c l r x y a b).const_mul _)]
  simp only [intervalIntegral.integral_const_mul,integratedMeanJ,integratedJ]

/-- Algebra of the integrated label protocol. The original report involves
the individual gate integrals. The replacement report involves only their
expectations under the cap response. -/
theorem integrated_A5 (D : Response X A) (F : ℝ → X → A → ℝ)
    (hc : ∀ x a, Continuous (fun s => F s x a)) (Q U : Response Y B)
    (c : Y → B → ℝ) (l r : ℝ) (x : X) (y : Y) (a : A) (b : B) :
    (∫ s in l..r, routedSlice D (F s) Q U (thresholdBits c s) x y a b) =
    Q.prob y b *
      (integratedJ F c l r x y a b + D.prob x a *
        ((r-l) - ∑ i, integratedJ F c l r x y i b))
      + U.prob y b *
      (integratedA F l r x a + D.prob x a * ((r-l) - ∑ i, integratedA F l r x i) -
        integratedMeanJ F c Q l r x y a + D.prob x a *
          ∑ i, integratedMeanJ F c Q l r x y i) := by
  let q := Q.prob y b
  let u := U.prob y b
  let d := D.prob x a
  let G := fun s => gateBit (thresholdBits c s y b)
  let H := fun s => gateMean Q (thresholdBits c s) y
  have he (s : ℝ) :
      routedSlice D (F s) Q U (thresholdBits c s) x y a b =
      q * (F s x a * G s + d * (1 - ∑ i, F s x i * G s)) +
        u * (F s x a + d*(1-∑ i, F s x i) - F s x a * H s +
          d * ∑ i, F s x i * H s) := by
    rw [manuscript_A5]
    dsimp [q,u,d,G,H,fill]
    simp only [← Finset.sum_mul]
    ring
  simp_rw [he]
  have hJ (i : A) : IntervalIntegrable (fun s => F s x i * G s) volume l r :=
    integratedJ_integrable F hc c l r x y i b
  have hH (i : A) : IntervalIntegrable (fun s => F s x i * H s) volume l r := by
    have e (s : ℝ) : F s x i * H s =
        ∑ j, Q.prob y j * (F s x i * gateBit (thresholdBits c s y j)) := by
      simp only [H,gateMean,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    simp_rw [e]
    convert (IntervalIntegrable.sum Finset.univ fun j _ =>
      (integratedJ_integrable F hc c l r x y i j).const_mul (Q.prob y j)) using 1
    funext s
    simp only [Finset.sum_apply]
  have hi (i : A) : IntervalIntegrable (fun s => F s x i) volume l r :=
    (hc x i).intervalIntegrable _ _
  have hn : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume l r :=
    continuous_const.intervalIntegrable _ _
  have hJsum : IntervalIntegrable (fun s => ∑ i, F s x i * G s) volume l r := by
    convert (IntervalIntegrable.sum Finset.univ fun i _ => hJ i) using 1
    funext s
    simp only [Finset.sum_apply]
  have hHsum : IntervalIntegrable (fun s => ∑ i, F s x i * H s) volume l r := by
    convert (IntervalIntegrable.sum Finset.univ fun i _ => hH i) using 1
    funext s
    simp only [Finset.sum_apply]
  have hisum : IntervalIntegrable (fun s => ∑ i, F s x i) volume l r := by
    convert (IntervalIntegrable.sum Finset.univ fun i _ => hi i) using 1
    funext s
    simp only [Finset.sum_apply]
  rw [intervalIntegral.integral_add
    (((hJ a).add ((hn.sub hJsum).const_mul d)).const_mul q)
    (((((hi a).add ((hn.sub hisum).const_mul d)).sub (hH a)).add (hHsum.const_mul d)).const_mul u),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hJ a) ((hn.sub hJsum).const_mul d),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_sub hn hJsum,
    intervalIntegral.integral_finsetSum (fun i _ => hJ i),
    intervalIntegral.integral_add
      (((hi a).add ((hn.sub hisum).const_mul d)).sub (hH a)) (hHsum.const_mul d),
    intervalIntegral.integral_sub ((hi a).add ((hn.sub hisum).const_mul d)) (hH a),
    intervalIntegral.integral_add (hi a) ((hn.sub hisum).const_mul d),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_sub hn hisum,
    intervalIntegral.integral_finsetSum (fun i _ => hi i),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (fun i _ => hH i)]
  simp only [intervalIntegral.integral_const,smul_eq_mul,mul_one,integratedA,integratedJ,H,
    integral_gate_a F hc, q, u, d, G]

end
end SingleCopyGisin.Svetlichny.PrivateFourParty
