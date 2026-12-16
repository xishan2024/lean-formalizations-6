module

public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

open MeasureTheory

namespace SingleCopyGisin.Svetlichny.PrivateHaar

/-- An invariant probability on inputs whose measurable equivariant image lies
    almost surely in one orbit has exactly the Haar orbit law. -/
theorem invariantInput_pushforward_eq_haar {G Y X : Type*}
    [Group G] [MeasurableSpace G] [MeasurableMul G]
    [MeasurableSpace Y] [MeasurableSpace X] [MulAction G X]
    (μ : Measure G) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [μ.IsMulRightInvariant] (x₀ : X) (act : G → Y → Y) (q : Y → X)
    (ha : ∀ g, MeasurePreserving (act g) ν ν) (hq : Measurable q)
    (hact : Measurable fun p : G × X => p.1 • p.2)
    (heq : ∀ g y, q (act g y) = g • q y)
    (horbit : ∀ᵐ y ∂ν, ∃ g : G, g • x₀ = q y) :
    ν.map q = μ.map (fun g => g • x₀) := by
  classical
  have hb : Measurable (fun g : G => g • x₀) := hact.comp (measurable_id.prodMk measurable_const)
  ext S hS
  rw [Measure.map_apply hq hS, Measure.map_apply hb hS]
  let f : X → ℝ := S.indicator (fun _ => 1)
  have hf : Measurable f := measurable_const.indicator hS
  have hfM (x : X) : ‖f x‖ ≤ 1 := by by_cases h : x ∈ S <;> simp [f,h]
  have hi : Integrable (Function.uncurry fun g : G => fun y : Y => f (g • q y)) (μ.prod ν) :=
    (integrable_const 1).mono' (hf.comp (hact.comp (measurable_fst.prodMk (hq.comp measurable_snd)))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => hfM _)
  have hinv (g : G) : ∫ y, f (g • q y) ∂ν = ∫ y, f (q y) ∂ν := by
    simp_rw [← heq]
    have hh := integral_map (ha g).measurable.aemeasurable (f := f ∘ q)
      ((hf.comp hq).aestronglyMeasurable (μ := ν.map (act g)))
    rw [(ha g).map_eq] at hh
    exact hh.symm
  have hpoint : ∀ᵐ y ∂ν, (∫ g, f (g • q y) ∂μ) = ∫ g, f (g • x₀) ∂μ := by
    filter_upwards [horbit] with y hy
    obtain ⟨h,hh⟩ := hy
    simp_rw [← hh,← mul_smul]
    exact integral_mul_right_eq_self (fun g : G => f (g • x₀)) h
  have hmean : (∫ y, f (q y) ∂ν) = ∫ g, f (g • x₀) ∂μ := calc
    _ = ∫ g : G, ∫ y, f (g • q y) ∂ν ∂μ := by simp_rw [hinv]; simp
    _ = ∫ y, ∫ g : G, f (g • q y) ∂μ ∂ν := integral_integral_swap hi
    _ = _ := by rw [integral_congr_ae hpoint]; simp
  have hleft : (fun y => f (q y)) = (q ⁻¹' S).indicator (fun _ => 1) := by
    ext y
    by_cases hy : q y ∈ S <;> simp [f,hy]
  have hright : (fun g : G => f (g • x₀)) = ((fun g : G => g • x₀) ⁻¹' S).indicator (fun _ => 1) := by
    ext g
    by_cases hg : g • x₀ ∈ S <;> simp [f,hg]
  rw [hleft, hright] at hmean
  change (∫ x, (q ⁻¹' S).indicator (1 : Y → ℝ) x ∂ν) =
    (∫ x, ((fun g : G => g • x₀) ⁻¹' S).indicator (1 : G → ℝ) x ∂μ) at hmean
  rw [integral_indicator_one (hq hS), integral_indicator_one (hb hS)] at hmean
  simpa only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] using congrArg ENNReal.ofReal hmean

#print axioms invariantInput_pushforward_eq_haar

end SingleCopyGisin.Svetlichny.PrivateHaar
