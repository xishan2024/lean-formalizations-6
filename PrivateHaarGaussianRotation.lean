module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Topology Interval ProbabilityTheory

namespace SingleCopyGisin.Svetlichny.PrivateHaar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def rotationSlope (f : E → ℝ) (θ : ℝ) (p : E × E) : ℝ :=
  fderiv ℝ f (ContinuousLinearMap.rotation θ p).1 (ContinuousLinearMap.rotation θ p).2

theorem rotationSlope_hasDerivAt (f : E → ℝ) (hf : Differentiable ℝ f)
    (p : E × E) (θ : ℝ) :
    HasDerivAt (fun t => f (ContinuousLinearMap.rotation t p).1) (rotationSlope f θ p) θ := by
  have ht : HasDerivAt (fun t => Real.cos t • p.1 + Real.sin t • p.2)
      (-Real.sin θ • p.1 + Real.cos θ • p.2) θ :=
    ((Real.hasDerivAt_cos θ).smul_const p.1).add ((Real.hasDerivAt_sin θ).smul_const p.2)
  have h := ((hf (ContinuousLinearMap.rotation θ p).1).hasFDerivAt).comp_hasDerivAt θ ht
  change HasDerivAt (fun t => f (Real.cos t • p.1 + Real.sin t • p.2)) _ θ at h
  simpa only [ContinuousLinearMap.rotation_apply,rotationSlope] using h

theorem continuous_rotationSlope (f : E → ℝ) (hf : ContDiff ℝ 1 f) (p : E × E) :
    Continuous (fun t => rotationSlope f t p) := by
  have h₁ : Continuous (fun t => Real.cos t • p.1 + Real.sin t • p.2) := by fun_prop
  have h₂ : Continuous (fun t => -Real.sin t • p.1 + Real.cos t • p.2) := by fun_prop
  exact (hf.continuous_fderiv (by norm_num)).comp h₁ |>.clm_apply h₂

theorem rotationSlope_integral (f : E → ℝ) (hf : ContDiff ℝ 1 f) (p : E × E) :
    (∫ θ in 0..Real.pi/2, rotationSlope f θ p) = f p.2 - f p.1 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ _ => rotationSlope_hasDerivAt f (hf.differentiable (by norm_num)) p θ)
    ((continuous_rotationSlope f hf p).intervalIntegrable 0 (Real.pi/2))
  simpa [ContinuousLinearMap.rotation_apply] using h

theorem rotationSlope_jensen (f : E → ℝ) (hf : ContDiff ℝ 1 f)
    (p : E × E) (q : ℝ) :
    Real.exp (q*(f p.2 - f p.1)) ≤
      ⨍ θ in Set.Ioc 0 (Real.pi/2), Real.exp ((q*(Real.pi/2))*rotationSlope f θ p) := by
  let T : ℝ := Real.pi/2
  have hp : 0 < T := by dsimp [T]; positivity
  let g (θ : ℝ) := (q*T) * rotationSlope f θ p
  have hc : Continuous g := continuous_const.mul (continuous_rotationSlope f hf p)
  have h' : volume (Set.Ioc 0 T) ≠ 0 := by simp [Real.volume_Ioc, hp]
  have h'' : volume (Set.Ioc 0 T) ≠ ∞ := by simp [Real.volume_Ioc]
  have hJ := convexOn_exp.map_set_average_le Real.continuous_exp.continuousOn
    isClosed_univ h' h'' (Filter.Eventually.of_forall (fun _ => Set.mem_univ _))
    (hc.intervalIntegrable 0 T).1 ((Real.continuous_exp.comp hc).intervalIntegrable 0 T).1
  have hAvg : (⨍ θ in Set.Ioc 0 T, g θ) = q*(f p.2-f p.1) := by
    rw [setAverage_eq,measureReal_def,Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal hp.le,smul_eq_mul]
    rw [← intervalIntegral.integral_of_le hp.le]
    unfold g
    rw [intervalIntegral.integral_const_mul,show T = Real.pi/2 from rfl,rotationSlope_integral f hf p]
    field_simp
  simpa only [hAvg,g,T] using hJ

section Gaussian

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem stdGaussian_dual_exp_integral (l : StrongDual ℝ E) (s : ℝ) :
    (∫ y, Real.exp (s*l y) ∂stdGaussian E) = Real.exp (‖l‖^2*s^2/2) := by
  change mgf l (stdGaussian E) s = _
  have h : HasLaw l (gaussianReal 0 (‖l‖^2).toNNReal) (stdGaussian E) :=
    ⟨l.continuous.measurable.aemeasurable, by
      rw [IsGaussian.map_eq_gaussianReal,integral_strongDual_stdGaussian,variance_dual_stdGaussian]⟩
  rw [mgf_gaussianReal h]
  simp [Real.toNNReal_of_nonneg (sq_nonneg ‖l‖)]

theorem stdGaussian_rotationSlope_exp_lintegral (f : E → ℝ) (hf : ContDiff ℝ 1 f)
    {L : ℝ} (hL : 0 ≤ L) (hbound : ∀ x, ‖fderiv ℝ f x‖ ≤ L) (θ s : ℝ) :
    (∫⁻ p, ENNReal.ofReal (Real.exp (s*rotationSlope f θ p)) ∂(stdGaussian E).prod (stdGaussian E))
      ≤ ENNReal.ofReal (Real.exp (L^2*s^2/2)) := by
  let μ := stdGaussian E
  let h (p : E × E) := ENNReal.ofReal (Real.exp (s*fderiv ℝ f p.1 p.2))
  have hmeas : Measurable h := by
    have hc : Continuous (fun p : E×E => fderiv ℝ f p.1 p.2) :=
      ((hf.continuous_fderiv (by norm_num)).comp continuous_fst).clm_apply continuous_snd
    unfold h
    exact Measurable.ennreal_ofReal (Real.continuous_exp.comp (continuous_const.mul hc)).measurable
  have hmp := IsGaussian.map_rotation_eq_self (integral_id_stdGaussian (E:=E)) θ
  change (∫⁻ p, h (ContinuousLinearMap.rotation θ p) ∂μ.prod μ) ≤ _
  rw [← lintegral_map hmeas (ContinuousLinearMap.rotation θ).continuous.measurable, hmp]
  rw [lintegral_prod _ hmeas.aemeasurable]
  apply (lintegral_mono (g := fun _ => ENNReal.ofReal (Real.exp (L^2*s^2/2))) ?_).trans_eq
      (by simp [μ])
  intro x
  let l := fderiv ℝ f x
  have hI : Integrable (fun y => Real.exp (s*l y)) μ := by
    change Integrable (fun y => Real.exp (s * l y)) (stdGaussian E)
    rw [← mgf_pos_iff]
    rw [show mgf l (stdGaussian E) s = Real.exp (‖l‖^2*s^2/2) from stdGaussian_dual_exp_integral l s]
    positivity
  change (∫⁻ y, ENNReal.ofReal (Real.exp (s*l y)) ∂μ) ≤ _
  rw [← ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall (fun _ => Real.exp_nonneg _)),
    stdGaussian_dual_exp_integral]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.2
  gcongr
  exact hbound x

#print axioms stdGaussian_dual_exp_integral
#print axioms stdGaussian_rotationSlope_exp_lintegral

theorem stdGaussian_exp_difference_lintegral (f : E → ℝ) (hf : ContDiff ℝ 1 f)
    {L : ℝ} (hL : 0 ≤ L) (hbound : ∀ x, ‖fderiv ℝ f x‖ ≤ L) (s : ℝ) :
    (∫⁻ p : E×E, ENNReal.ofReal (Real.exp (s*(f p.2-f p.1)))
      ∂(stdGaussian E).prod (stdGaussian E)) ≤
      ENNReal.ofReal (Real.exp (L^2*(s*(Real.pi/2))^2/2)) := by
  let T : ℝ := Real.pi/2
  have hT : 0 < T := by dsimp [T]; positivity
  let I : Set ℝ := Set.Ioc 0 T
  let ν : Measure ℝ := (volume I)⁻¹ • volume.restrict I
  have h0 : volume I ≠ 0 := by simp [I, Real.volume_Ioc, hT]
  have hfinite : volume I ≠ ∞ := by simp [I, Real.volume_Ioc]
  letI : IsProbabilityMeasure ν := ⟨by
    simp [ν, Measure.smul_apply, ENNReal.inv_mul_cancel h0 hfinite]⟩
  let μ := (stdGaussian E).prod (stdGaussian E)
  let j (p : E×E) (t : ℝ) := Real.exp ((s*T)*rotationSlope f t p)
  have hfJ (p) : Integrable (j p) ν := by
    have hc : Continuous (j p) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_rotationSlope f hf p))
    apply Integrable.smul_measure (hc.intervalIntegrable 0 T).1
    exact ENNReal.inv_ne_top.mpr h0
  have hmeas : Measurable (Function.uncurry (fun (p : E×E) (t : ℝ) => ENNReal.ofReal (j p t))) := by
    let ψ (p : (E×E)×ℝ) := ContinuousLinearMap.rotation p.2 p.1
    have hc : Continuous ψ := by
      change Continuous (fun p : (E×E)×ℝ =>
        (Real.cos p.2 • p.1.1 + Real.sin p.2 • p.1.2, -Real.sin p.2 • p.1.1 + Real.cos p.2 • p.1.2))
      fun_prop
    have hi : Continuous (fun p : (E×E)×ℝ => fderiv ℝ f (ψ p).1 (ψ p).2) :=
      ((hf.continuous_fderiv (by norm_num)).comp (continuous_fst.comp hc)).clm_apply (continuous_snd.comp hc)
    exact (Real.continuous_exp.comp (continuous_const.mul hi)).measurable.ennreal_ofReal
  calc
    _ ≤ ∫⁻ p, ∫⁻ t, ENNReal.ofReal (j p t) ∂ν ∂μ := by
      apply lintegral_mono
      intro p
      have h := rotationSlope_jensen f hf p s
      change Real.exp (s*(f p.2-f p.1)) ≤ ⨍ t in I, j p t at h
      rw [setAverage_eq'] at h
      exact (ENNReal.ofReal_le_ofReal h).trans_eq
        (ofReal_integral_eq_lintegral_ofReal (hfJ p) (Filter.Eventually.of_forall (fun _ => Real.exp_nonneg _)))
    _ = ∫⁻ t, ∫⁻ p, ENNReal.ofReal (j p t) ∂μ ∂ν := lintegral_lintegral_swap hmeas.aemeasurable
    _ ≤ _ := by
      apply (lintegral_mono (g := fun _ => ENNReal.ofReal (Real.exp (L^2*(s*T)^2/2))) ?_).trans_eq
        (by simp [T])
      intro t
      exact stdGaussian_rotationSlope_exp_lintegral f hf hL hbound t (s*T)

#print axioms stdGaussian_exp_difference_lintegral

theorem stdGaussian_exp_centered_lintegral (f : E → ℝ) (hf : ContDiff ℝ 1 f)
    {L M : ℝ} (hL : 0 ≤ L) (hbound : ∀ x, ‖fderiv ℝ f x‖ ≤ L)
    (hM : ∀ x, |f x| ≤ M) (s : ℝ) :
    let μ := stdGaussian E
    let m := ∫ x, f x ∂μ
    (∫⁻ x, ENNReal.ofReal (Real.exp (s * (f x-m))) ∂μ) ≤
      ENNReal.ofReal (Real.exp (L^2*(s*(Real.pi/2))^2/2)) := by
  let μ := stdGaussian E
  let m := ∫ x, f x ∂μ
  have hf₀ : Continuous f := hf.continuous
  have hi : Integrable f μ := by
    apply (integrable_const M).mono' hf.continuous.measurable.aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs] using hM x)
  have hpoint (x : E) :
      ENNReal.ofReal (Real.exp (s*(f x-m))) ≤
        ∫⁻ y, ENNReal.ofReal (Real.exp (s*(f x-f y))) ∂μ := by
    let g (y : E) := s*(f x-f y)
    have hg : Continuous g := continuous_const.mul (continuous_const.sub hf.continuous)
    have hj : Integrable g μ := (integrable_const (f x) |>.sub hi).const_mul _
    have hE : Integrable (fun y => Real.exp (g y)) μ := by
      apply (integrable_const (Real.exp (|s| * (2*M)))).mono'
        (Real.continuous_exp.comp hg).measurable.aestronglyMeasurable
      refine Filter.Eventually.of_forall (fun y => ?_)
      change ‖Real.exp (g y)‖ ≤ Real.exp (|s| * (2*M))
      rw [Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
      apply Real.exp_le_exp.2
      calc
        g y ≤ |g y| := le_abs_self _
        _ = |s| * |f x-f y| := abs_mul _ _
        _ ≤ |s| * (2*M) := by
          apply mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (abs_nonneg _)
          linarith [hM x,hM y]
    have hJ := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn
      isClosed_univ (Filter.Eventually.of_forall (fun _ => Set.mem_univ _)) hj hE
    have hmean : (∫ y, g y ∂μ) = s*(f x-m) := by
      simp [g,m,integral_const_mul,integral_sub (integrable_const _) hi]
    rw [hmean] at hJ
    exact (ENNReal.ofReal_le_ofReal hJ).trans_eq
      (ofReal_integral_eq_lintegral_ofReal hE (Filter.Eventually.of_forall (fun _ => Real.exp_nonneg _)))
  change (∫⁻ x, ENNReal.ofReal (Real.exp (s*(f x-m))) ∂μ) ≤ _
  calc
    _ ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal (Real.exp (s*(f x - f y))) ∂μ ∂μ := lintegral_mono hpoint
    _ = ∫⁻ p : E×E, ENNReal.ofReal (Real.exp (s*(f p.2 - f p.1))) ∂μ.prod μ := by
      symm
      exact lintegral_prod_symm' _ (by fun_prop)
    _ ≤ _ := stdGaussian_exp_difference_lintegral f hf hL hbound s

theorem stdGaussian_pisier_oneSide (f : E → ℝ) (hf : ContDiff ℝ 1 f)
    {L M r : ℝ} (hL : 0 < L) (hr : 0 < r) (hbound : ∀ x, ‖fderiv ℝ f x‖ ≤ L)
    (hM : ∀ x, |f x| ≤ M) :
    let μ := stdGaussian E
    let m := ∫ x, f x ∂μ
    μ {x | m+r ≤ f x} ≤ ENNReal.ofReal (Real.exp (-r^2/(2*(L*(Real.pi/2))^2))) := by
  let μ := stdGaussian E
  let m := ∫ x, f x ∂μ
  let B := L*(Real.pi/2)
  have hB : 0 < B := by dsimp [B]; positivity
  let s := r/B^2
  have hs : 0 < s := by dsimp [s]; positivity
  let g (x : E) := ENNReal.ofReal (Real.exp (s * (f x - m)))
  have hf₀ : Continuous f := hf.continuous
  have hg₀ : Measurable g := by unfold g; fun_prop
  have hg := hg₀.aemeasurable (μ:=μ)
  have hp : ENNReal.ofReal (Real.exp (s*r)) ≠ 0 := by positivity
  have hm := meas_ge_le_lintegral_div hg hp ENNReal.ofReal_ne_top
  have hmono : {x : E | m+r ≤ f x} ⊆ {x | ENNReal.ofReal (Real.exp (s*r)) ≤ g x} := by
    intro x hx
    change m+r ≤ f x at hx
    apply ENNReal.ofReal_le_ofReal
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) hs.le)
  change μ {x | m+r ≤ f x} ≤ ENNReal.ofReal (Real.exp (-r^2/(2*B^2)))
  apply (measure_mono hmono).trans (hm.trans ?_)
  have hc := stdGaussian_exp_centered_lintegral f hf hL.le hbound hM s
  have hopt : L^2*(s*(Real.pi/2))^2/2 - s*r = -r^2/(2*B^2) := by
    dsimp [s,B]
    field_simp [ne_of_gt hL,ne_of_gt Real.pi_pos]
    ring
  calc
    _ ≤ ENNReal.ofReal (Real.exp (L^2*(s*(Real.pi/2))^2/2)) /
        ENNReal.ofReal (Real.exp (s*r)) := by gcongr
    _ = _ := by rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _),← Real.exp_sub,hopt]

#print axioms stdGaussian_exp_centered_lintegral
#print axioms stdGaussian_pisier_oneSide

open ContinuousLinearMap Metric Filter
open scoped Convolution

/-- Uniform smoothing by a positive normalized bump preserves both the
    global Lipschitz constant and the bound on the test. -/
theorem smoothApprox_bounded_lipschitz {f : E → ℝ} {L : NNReal} {M ε : ℝ}
    (hf : LipschitzWith L f) (hM : ∀ x, |f x| ≤ M) (hε : 0 < ε) :
    ∃ g : E → ℝ, ContDiff ℝ 1 g ∧ LipschitzWith L g ∧
      (∀ x, |g x| ≤ M) ∧ ∀ x, |g x - f x| ≤ ε := by
  let r : ℝ := ε / ((L:ℝ)+1)
  have hr : 0 < r := by dsimp [r]; positivity
  let φ : ContDiffBump (0 : E) := ⟨r/2, r, half_pos hr, half_lt_self hr⟩
  let g := φ.normed (volume : Measure E) ⋆[lsmul ℝ ℝ, volume] f
  have hfI : LocallyIntegrable f (volume : Measure E) := hf.continuous.locallyIntegrable
  have hgC : ContDiff ℝ 1 g :=
    φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed hfI
  have hI (x : E) : Integrable (fun t => φ.normed volume t * f (x-t)) :=
    (φ.hasCompactSupport_normed.convolutionExists_left_of_continuous_right (lsmul ℝ ℝ)
      φ.continuous_normed.locallyIntegrable hf.continuous x).integrable
  have hg (x) : g x = ∫ t, φ.normed volume t * f (x-t) := by
    dsimp only [g]
    rw [convolution_def]
    rfl
  refine ⟨g,hgC,LipschitzWith.of_dist_le_mul (fun x y => ?_),fun x => ?_,fun x => ?_⟩
  · rw [Real.dist_eq,hg,hg,← integral_sub (hI x) (hI y),← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hi : Integrable (fun t : E => φ.normed volume t * ((L:ℝ) * dist x y)) :=
      φ.integrable_normed.mul_const _
    have hmono : (∫ t, ‖φ.normed volume t * f (x-t) - φ.normed volume t * f (y-t)‖) ≤
        ∫ t, φ.normed volume t * ((L:ℝ) * dist x y) := by
      apply integral_mono ((hI x).sub (hI y)).norm hi
      intro t
      change ‖φ.normed volume t * f (x-t) - φ.normed volume t * f (y-t)‖ ≤
        φ.normed volume t * ((L:ℝ) * dist x y)
      rw [← mul_sub,norm_mul,Real.norm_eq_abs,abs_of_nonneg (φ.nonneg_normed _),
        ← dist_eq_norm]
      apply mul_le_mul_of_nonneg_left _ (φ.nonneg_normed t)
      simpa only [dist_sub_right] using hf.dist_le_mul (x-t) (y-t)
    exact hmono.trans_eq (by rw [integral_mul_const,φ.integral_normed,one_mul])
  · rw [hg,← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hi : Integrable (fun t : E => φ.normed volume t * M) := φ.integrable_normed.mul_const _
    apply (integral_mono (hI x).norm hi (fun t => ?_)).trans_eq
      (by rw [integral_mul_const,φ.integral_normed,one_mul])
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (φ.nonneg_normed _),Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hM (x-t)) (φ.nonneg_normed _)
  · change dist (g x) (f x) ≤ ε
    apply φ.dist_normed_convolution_le (μ:=volume) hf.continuous.aestronglyMeasurable
    intro y hy
    have hdist : dist y x ≤ r := (mem_ball.1 hy).le
    apply (hf.dist_le_mul y x).trans
    apply (mul_le_mul_of_nonneg_left hdist L.coe_nonneg).trans
    dsimp [r]
    rw [mul_div_assoc']
    exact (div_le_iff₀ (by positivity : 0 < (L:ℝ) + 1)).2 (by nlinarith)

theorem stdGaussian_lipschitz_oneSide (f : E → ℝ) {L : NNReal} {M r : ℝ}
    (hL : 0 < L) (hr : 0 < r) (hf : LipschitzWith L f)
    (hM : ∀ x, |f x| ≤ M) :
    let μ := stdGaussian E
    let m := ∫ x, f x ∂μ
    μ {x | m+r ≤ f x} ≤
      ENNReal.ofReal (Real.exp (-r^2/(2*((L:ℝ)*(Real.pi/2))^2))) := by
  let μ := stdGaussian E
  let m := ∫ x, f x ∂μ
  let A : Set E := {x | m+r ≤ f x}
  let h (t : ℝ) := ENNReal.ofReal (Real.exp (-t^2/(2*((L:ℝ)*(Real.pi/2))^2)))
  change μ A ≤ h r
  have hcont : Continuous h := by
    unfold h
    exact ENNReal.continuous_ofReal.comp (by fun_prop)
  apply ge_of_tendsto (hcont.continuousWithinAt (s:=Set.Iio r) (x:=r))
  have hpos : Set.Ioi (0:ℝ) ∈ 𝓝[<] r := nhdsWithin_le_nhds (Ioi_mem_nhds hr)
  filter_upwards [self_mem_nhdsWithin, hpos] with t ht ht₀
  have ht : t < r := ht
  have ht₀ : 0 < t := ht₀
  let ε := (r-t)/2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨g,hgc,hgL,hgM,herr⟩ := smoothApprox_bounded_lipschitz hf hM hε
  let mg := ∫ x, g x ∂μ
  have hfI : Integrable f μ :=
    (integrable_const M).mono' hf.continuous.measurable.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun x => by simpa [Real.norm_eq_abs] using hM x))
  have hgI : Integrable g μ :=
    (integrable_const M).mono' hgc.continuous.measurable.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun x => by simpa [Real.norm_eq_abs] using hgM x))
  have hmean : |mg-m| ≤ ε := by
    have he := norm_integral_le_of_norm_le_const (μ:=μ) (f:=fun x => g x - f x)
      (Filter.Eventually.of_forall (fun x => by simpa [Real.norm_eq_abs] using herr x))
    rw [integral_sub hgI hfI] at he
    simpa [mg,m,Real.norm_eq_abs,μ] using he
  have hsub : A ⊆ {x | mg+t ≤ g x} := by
    intro x hx
    change m+r ≤ f x at hx
    have h₁ := (abs_le.mp hmean).2
    have h₂ := (abs_le.mp (herr x)).1
    dsimp [ε] at h₁ h₂
    change mg + t ≤ g x
    linarith
  refine (measure_mono hsub).trans ?_
  exact stdGaussian_pisier_oneSide g hgc (show (0:ℝ)<L by exact_mod_cast hL) ht₀
    (fun x => norm_fderiv_le_of_lipschitz ℝ hgL) hgM

#print axioms smoothApprox_bounded_lipschitz
#print axioms stdGaussian_lipschitz_oneSide
end Gaussian

open Set
section ConditionalTail
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem bounded_lipschitz_extension {f : E → ℝ} {S : Set E} {L : NNReal} {M : ℝ}
    (hM : 0 ≤ M) (hL : LipschitzOnWith L f S) (hf : ∀ x ∈ S, |f x| ≤ M) :
    ∃ g : E → ℝ, LipschitzWith L g ∧ EqOn g f S ∧ ∀ x, |g x| ≤ M := by
  obtain ⟨u,hu,hEq⟩ := hL.extend_real
  let g (x : E) := min (max (u x) (-M)) M
  refine ⟨g,(hu.max_const (-M)).min_const M,?_, ?_⟩
  · intro x hx
    dsimp [g]
    rw [← hEq hx, max_eq_left (abs_le.mp (hf x hx)).1, min_eq_left (abs_le.mp (hf x hx)).2]
  · intro x
    apply abs_le.mpr
    exact ⟨le_min (le_max_right _ _) (by linarith), min_le_right _ _⟩

theorem bounded_mean_condition_error {μ : Measure E} [IsProbabilityMeasure μ]
    {S : Set E} (hS : MeasurableSet S) (hp : μ S ≠ 0)
    {g : E → ℝ} {M : ℝ} (hg : Measurable g) (hM : ∀ x, |g x| ≤ M) :
    let ν := (μ S)⁻¹ • μ.restrict S
    |(∫ x, g x ∂μ) - ∫ x, g x ∂ν| ≤ 2*M*(μ Sᶜ).toReal := by
  let ν := (μ S)⁻¹ • μ.restrict S
  let m := ∫ x, g x ∂ν
  haveI : IsProbabilityMeasure ν := by
    constructor
    change (μ S)⁻¹ * (μ.restrict S) univ = 1
    rw [Measure.restrict_apply_univ, ENNReal.inv_mul_cancel hp (measure_ne_top _ _)]
  have hgI : Integrable g μ :=
    (integrable_const M).mono' hg.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun x => by simpa [Real.norm_eq_abs] using hM x))
  have hm : |m| ≤ M := by
    simpa [m,Real.norm_eq_abs, Measure.real] using
      (norm_integral_le_of_norm_le_const (μ:=ν) (f:=g)
        (Filter.Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs] using hM x)))
  have hSmean : (∫ x in S, (g x-m) ∂μ) = 0 := by
    have hν : (∫ x, (g x-m) ∂ν) = 0 := by
      have hgν : Integrable g ν :=
        (integrable_const M).mono' hg.aestronglyMeasurable
          (Filter.Eventually.of_forall (fun x => by simpa [Real.norm_eq_abs] using hM x))
      rw [integral_sub hgν (integrable_const m), integral_const]
      simp [m]
    change (∫ x, (g x-m) ∂((μ S)⁻¹ • μ.restrict S)) = 0 at hν
    rw [integral_smul_measure] at hν
    have hpos : ((μ S)⁻¹).toReal ≠ 0 := by
      exact ENNReal.toReal_ne_zero.mpr ⟨ENNReal.inv_ne_zero.mpr (measure_ne_top _ _),
        ENNReal.inv_ne_top.mpr hp⟩
    simp only [smul_eq_mul] at hν
    exact (mul_eq_zero.mp hν).resolve_left hpos
  have hi : Integrable (fun x => g x-m) μ := hgI.sub (integrable_const m)
  have hbound : ∀ x, ‖g x-m‖ ≤ 2*M := fun x => by
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans (by linarith [hM x])
  change |(∫ x, g x ∂μ) - m| ≤ _
  have hh : (∫ x, (g x-m) ∂μ) = (∫ x, g x ∂μ)-m := by
    rw [integral_sub hgI (integrable_const m), integral_const]
    simp
  rw [← hh, ← integral_add_compl hS hi, hSmean, zero_add, ← Real.norm_eq_abs]
  have hb := norm_integral_le_of_norm_le_const (μ:=μ.restrict Sᶜ) (f:=fun x => g x-m)
    (Filter.Eventually.of_forall hbound)
  simpa [Measure.real, Measure.restrict_apply_univ, mul_comm] using hb

#print axioms bounded_lipschitz_extension
#print axioms bounded_mean_condition_error

/-- Exact concentration transported through a Gaussian law conditioned on a good
    set. The threshold is reduced by the explicit conditioning error. -/
theorem gaussian_conditioned_score_tail
    {X : Type*} [MeasurableSpace X]
    {S : Set E} (hS : MeasurableSet S)
    (hp : stdGaussian E S ≠ 0)
    (q : E → X) (hq : Measurable q) (f : X → ℝ) (hf : Measurable f)
    {L : NNReal} {M r : ℝ} (hL : 0 < L) (hM : 0 ≤ M)
    (hLip : LipschitzOnWith L (f ∘ q) S) (hbf : ∀ x ∈ S, |f (q x)| ≤ M)
    (hr : 2*M*(stdGaussian E Sᶜ).toReal < r) :
    let μ := stdGaussian E
    let ν := (μ S)⁻¹ • μ.restrict S
    let ρ := ν.map q
    let m := ∫ x, f x ∂ρ
    let δ := 2*M*(μ Sᶜ).toReal
    ρ {x | m+r ≤ f x} ≤
      (μ S)⁻¹ * ENNReal.ofReal (Real.exp (-(r-δ)^2/(2*((L:ℝ)*(Real.pi/2))^2))) := by
  let μ := stdGaussian E
  let ν := (μ S)⁻¹ • μ.restrict S
  let ρ := ν.map q
  let m := ∫ x, f x ∂ρ
  let δ := 2*M*(μ Sᶜ).toReal
  let A : Set X := {x | m+r ≤ f x}
  have hA : MeasurableSet A := measurableSet_le measurable_const hf
  obtain ⟨g,hg,hEq,hgM⟩ := bounded_lipschitz_extension hM hLip hbf
  have hνle : ν ≪ μ.restrict S := Measure.smul_absolutelyContinuous
  have hνS : ∀ᵐ x ∂ν, x ∈ S := hνle.ae_le (ae_restrict_mem hS)
  have hm : m = ∫ x, g x ∂ν := by
    calc
      m = ∫ x, f (q x) ∂ν := integral_map hq.aemeasurable hf.aestronglyMeasurable
      _ = _ := integral_congr_ae (hνS.mono (fun x hx => (hEq hx).symm))
  have hErr : |(∫ x, g x ∂μ) - m| ≤ δ := by
    rw [hm]
    exact bounded_mean_condition_error hS hp hg.continuous.measurable hgM
  have hsub : (q ⁻¹' A) ∩ S ⊆ {x | (∫ y, g y ∂μ) + (r-δ) ≤ g x} := by
    intro x hx
    have H : m+r ≤ f (q x) := hx.1
    have he : g x = f (q x) := hEq hx.2
    have hh := (abs_le.mp hErr).2
    change (∫ y, g y ∂μ) + (r-δ) ≤ g x
    linarith
  change ρ A ≤ _
  rw [Measure.map_apply hq hA]
  change ((μ S)⁻¹ • μ.restrict S) (q ⁻¹' A) ≤ _
  rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (hq hA)]
  have hh := (measure_mono (μ:=μ) hsub).trans (stdGaussian_lipschitz_oneSide g hL (sub_pos.mpr hr) hg hgM)
  gcongr

#print axioms gaussian_conditioned_score_tail

end ConditionalTail


section ProductGaussian
open WithLp
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem stdGaussian_prod_toLp :
    ((stdGaussian E).prod (stdGaussian E)).map (toLp 2) =
      stdGaussian (WithLp 2 (E × E)) := by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_prod, charFun_stdGaussian, charFun_stdGaussian, charFun_stdGaussian,
    ← Complex.exp_add]
  congr 1
  have h : ‖t‖^2 = ‖t.ofLp.1‖^2 + ‖t.ofLp.2‖^2 := WithLp.prod_norm_sq_eq_of_L2 t
  have hc : (‖t‖:ℂ)^2 = (‖t.ofLp.1‖:ℂ)^2 + (‖t.ofLp.2‖:ℂ)^2 := by exact_mod_cast h
  rw [hc]
  ring

theorem stdGaussian_prod_ofLp :
    (stdGaussian (WithLp 2 (E × E))).map ofLp = (stdGaussian E).prod (stdGaussian E) := by
  rw [← stdGaussian_prod_toLp, Measure.map_map]
  · change ((stdGaussian E).prod (stdGaussian E)).map id = _
    rw [Measure.map_id]
  · exact (MeasurableEquiv.toLp 2 (E × E)).symm.measurable
  · exact (MeasurableEquiv.toLp 2 (E × E)).measurable

#print axioms stdGaussian_prod_toLp
#print axioms stdGaussian_prod_ofLp
end ProductGaussian

end SingleCopyGisin.Svetlichny.PrivateHaar
