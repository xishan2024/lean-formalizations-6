module

public import PrivateFourPartyIntegral

@[expose] public section

namespace SingleCopyGisin.Svetlichny.PrivateFourParty
open scoped BigOperators Interval
open MeasureTheory Set
noncomputable section
variable {X Y A B : Type} [Fintype A] [Fintype B]

def thresholdBits (c : Y → B → ℝ) (s : ℝ) (y : Y) (b : B) : Bool :=
  decide (c y b < s)

/-- Since a finite experiment has finitely many gate changes, the layer
integral lies in the finite local cone. Split at the exact gate locations;
there is no limit over approximate Bell experiments. -/
theorem finite_threshold_integral (D : Response X A) (F : ℝ → X → A → ℝ)
    (Q U : Response Y B) (c : Y → B → ℝ) (T : Finset ℝ) (l r : ℝ)
    (hlr : l ≤ r)
    (hc : ∀ x a, Continuous (fun t => F t x a))
    (hF : ∀ t ∈ Icc l r, ∀ x a, 0 ≤ F t x a)
    (hFT : ∀ t ∈ Icc l r, ∀ x, ∑ a, F t x a ≤ 1)
    (hT : ∀ y b, c y b ∈ Ioo l r → c y b ∈ T) :
    (∀ x y a b, IntervalIntegrable
      (fun s => routedSlice D (F s) Q U (thresholdBits c s) x y a b) volume l r) ∧
    InCone (fun x y a b => ∫ s in l..r, routedSlice D (F s) Q U (thresholdBits c s) x y a b) := by
  classical
  induction T using Finset.induction_on generalizing l r with
  | empty =>
    let G₀ := thresholdBits c ((l+r)/2)
    have hG (s : ℝ) (hs : s ∈ Ioo l r) : thresholdBits c s = G₀ := by
      funext y b
      have hn : c y b ∉ Ioo l r := fun hh => Finset.notMem_empty _ (hT y b hh)
      have he : c y b ≤ l ∨ r ≤ c y b := by
        by_contra! h
        exact hn ⟨h.1,h.2⟩
      rcases he with h|h
      · have h₁ : c y b < s := h.trans_lt hs.1
        have h₂ : c y b < (l+r)/2 := by rcases hs with ⟨h₃,h₄⟩; linarith
        simp [thresholdBits,G₀,h₁,h₂]
      · have h₁ : ¬ c y b < s := by rcases hs with ⟨h₁,h₂⟩; linarith
        have h₂ : ¬ c y b < (l+r)/2 := by linarith
        simp [thresholdBits,G₀,h₁,h₂]
    refine ⟨?_,integrated_slice_cone D F Q U _ G₀ l r hlr hc hF hFT hG⟩
    intro x y a b
    have hterm : Continuous (fun t => fill D (F t) x a) := by
      unfold fill
      exact (hc x a).add ((continuous_const.sub
        (continuous_finsetSum _ fun i _ => hc x i)).mul continuous_const)
    have hcont : Continuous (fun t => routedSlice D (F t) Q U G₀ x y a b) :=
      continuous_const.add (hterm.mul continuous_const)
    apply (hcont.intervalIntegrable l r).congr_uIoo
    rw [uIoo_of_le hlr]
    intro s hs
    change routedSlice D (F s) Q U G₀ x y a b =
      routedSlice D (F s) Q U (thresholdBits c s) x y a b
    rw [hG s hs]
  | insert k T hk ih =>
    by_cases hmem : k ∈ Ioo l r
    · have hlt : ∀ t ∈ Icc l k, t ∈ Icc l r := fun t ht => ⟨ht.1, ht.2.trans hmem.2.le⟩
      have hrt : ∀ t ∈ Icc k r, t ∈ Icc l r := fun t ht => ⟨hmem.1.le.trans ht.1, ht.2⟩
      have hT₁ (y : Y) (b : B) (h : c y b ∈ Ioo l k) : c y b ∈ T :=
        (Finset.mem_insert.mp (hT y b ⟨h.1,h.2.trans hmem.2⟩)).resolve_left h.2.ne
      have hT₂ (y : Y) (b : B) (h : c y b ∈ Ioo k r) : c y b ∈ T :=
        (Finset.mem_insert.mp (hT y b ⟨hmem.1.trans h.1,h.2⟩)).resolve_left h.1.ne'
      obtain ⟨hI₁, hC₁⟩ := ih l k hmem.1.le
        (fun t ht => hF t (hlt t ht)) (fun t ht => hFT t (hlt t ht)) hT₁
      obtain ⟨hI₂, hC₂⟩ := ih k r hmem.2.le
        (fun t ht => hF t (hrt t ht)) (fun t ht => hFT t (hrt t ht)) hT₂
      refine ⟨fun x y a b => (hI₁ x y a b).trans (hI₂ x y a b),?_⟩
      convert hC₁.add hC₂ using 1
      funext x y a b
      exact (intervalIntegral.integral_add_adjacent_intervals (hI₁ x y a b) (hI₂ x y a b)).symm
    · have hT' (y : Y) (b : B) (h : c y b ∈ Ioo l r) : c y b ∈ T :=
        (Finset.mem_insert.mp (hT y b h)).resolve_left fun he => hmem (he ▸ h)
      exact ih l r hlr hF hFT hT'

/-- For finite measurement settings and outcomes, the actual gate change set
is the image of the product of Bob's setting and outcome types. -/
theorem all_threshold_integral [Fintype Y] (D : Response X A) (F : ℝ → X → A → ℝ)
    (Q U : Response Y B) (c : Y → B → ℝ) (l r : ℝ) (hlr : l ≤ r)
    (hc : ∀ x a, Continuous (fun t => F t x a))
    (hF : ∀ t ∈ Icc l r, ∀ x a, 0 ≤ F t x a)
    (hFT : ∀ t ∈ Icc l r, ∀ x, ∑ a, F t x a ≤ 1) :
    InCone (fun x y a b => ∫ s in l..r, routedSlice D (F s) Q U (thresholdBits c s) x y a b) := by
  classical
  let T := Finset.univ.image (fun yb : Y × B => c yb.1 yb.2)
  exact (finite_threshold_integral D F Q U c T l r hlr hc hF hFT
    (fun y b _ => Finset.mem_image.mpr ⟨(y,b),Finset.mem_univ _,rfl⟩)).2

end
end SingleCopyGisin.Svetlichny.PrivateFourParty
