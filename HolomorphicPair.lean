module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Tactic

@[expose] public section

namespace SingleCopyGisin.PairPencil
open Filter

/-- If a holomorphic coordinate and its conjugate are both holomorphic,
its complex differential must vanish. Works in several variables. -/
theorem fderiv_zero_of_holomorphic_conjugate
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f g : E → ℂ) (x : E)
    (hf : DifferentiableAt ℂ f x) (hg : DifferentiableAt ℂ g x)
    (heq : g =ᶠ[nhds x] fun y => star (f y)) :
    fderiv ℂ f x = 0 := by
  haveI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  let C := Complex.conjCLE.toContinuousLinearMap
  have hfR := hf.hasFDerivAt.restrictScalars ℝ
  have hgR := hg.hasFDerivAt.restrictScalars ℝ
  have hc := (C.hasFDerivAt.comp x hfR).congr_of_eventuallyEq heq
  have hD := hgR.unique hc
  ext v
  have H (u : E) : (fderiv ℂ g x) u = star ((fderiv ℂ f x) u) := by
    exact DFunLike.congr_fun hD u
  have hI := H (Complex.I • v)
  rw [ContinuousLinearMap.map_smul,ContinuousLinearMap.map_smul, H v] at hI
  have he : Complex.I * star ((fderiv ℂ f x) v) =
      -(Complex.I * star ((fderiv ℂ f x) v)) := by
    simpa [smul_eq_mul,star_mul,Complex.conj_I,mul_comm] using hI
  have hzero : Complex.I * star ((fderiv ℂ f x) v) = 0 := by
    linear_combination (1/2 : ℂ) * he
  exact star_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left Complex.I_ne_zero)

#print axioms fderiv_zero_of_holomorphic_conjugate

theorem holomorphic_orthogonal_coordinates_constant
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f g : E → ℂ) (U : Set E) (hU : IsOpen U) (hC : IsPreconnected U)
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    (horth : ∀ x ∈ U, 1 + star (f x) * g x = 0)
    {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    f x = f y ∧ g x = g y := by
  have hgn (z : E) (hz : z ∈ U) : g z ≠ 0 := by
    intro h
    simpa [h] using horth z hz
  have hfn (z : E) (hz : z ∈ U) : star (f z) ≠ 0 := by
    intro h
    simpa [h] using horth z hz
  have hconj (z : E) (hz : z ∈ U) : -(g z)⁻¹ = star (f z) := by
    field_simp [hgn z hz]
    linear_combination -(horth z hz)
  have hdiff z (hz : z ∈ U) : fderiv ℂ f z = 0 := by
    apply fderiv_zero_of_holomorphic_conjugate f (fun w => -(g w)⁻¹) z
      ((hf z hz).differentiableAt (hU.mem_nhds hz))
    · exact ((hg z hz).differentiableAt (hU.mem_nhds hz)).inv (hgn z hz) |>.neg
    · filter_upwards [hU.mem_nhds hz] with w hw
      exact hconj w hw
  have hef := hU.is_const_of_fderiv_eq_zero hC hf (fun z hz => hdiff z hz) hx hy
  refine ⟨hef, ?_⟩
  apply mul_left_cancel₀ (hfn x hx)
  have hy' := horth y hy
  rw [← hef] at hy'
  linear_combination (horth x hx) - hy'

#print axioms holomorphic_orthogonal_coordinates_constant


theorem holomorphic_two_roots
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (a b c : E → ℂ) (x₀ : E)
    (ha : Differentiable ℂ a) (hb : Differentiable ℂ b) (hc : Differentiable ℂ c)
    (ha₀ : a x₀ ≠ 0) (hd₀ : b x₀ ^ 2 - 4*a x₀*c x₀ ≠ 0) :
    ∃ (U : Set E) (r s : E → ℂ), IsOpen U ∧ x₀ ∈ U ∧
      DifferentiableOn ℂ r U ∧ DifferentiableOn ℂ s U ∧
      ∀ x ∈ U, r x ≠ s x ∧
        a x*(r x)^2+b x*r x+c x=0 ∧ a x*(s x)^2+b x*s x+c x=0 := by
  let D x := b x ^ 2 - 4*a x*c x
  have hD : Differentiable ℂ D := by dsimp [D]; fun_prop
  let D₀ := D x₀
  have hD₀ : D₀ ≠ 0 := hd₀
  let j := Complex.exp (Complex.log D₀/2)
  have j2 : j^2 = D₀ := by
    dsimp [j]
    rw [pow_two,← Complex.exp_add]
    convert Complex.exp_log hD₀ using 2
    ring
  let v x := D x / D₀
  have hv : Differentiable ℂ v := by
    simpa only [v,div_eq_mul_inv] using hD.mul_const D₀⁻¹
  let U := {x | a x ≠ 0} ∩ v ⁻¹' Complex.slitPlane
  have hU : IsOpen U :=
    (isClosed_eq ha.continuous continuous_const).isOpen_compl.inter
      (Complex.isOpen_slitPlane.preimage hv.continuous)
  have hx₀ : x₀ ∈ U := by
    refine ⟨ha₀,?_⟩
    change D₀/D₀ ∈ Complex.slitPlane
    rw [div_self hD₀]
    exact Complex.one_mem_slitPlane
  let q x := j * Complex.exp (Complex.log (v x)/2)
  have hq : DifferentiableOn ℂ q U := by
    intro x hx
    have hlog := (Complex.differentiableAt_log hx.2).comp x (hv x)
    exact ((differentiableAt_const j).mul
      (Complex.differentiable_exp.differentiableAt.comp x (by simpa only [div_eq_mul_inv] using! hlog.mul_const ((2:ℂ)⁻¹)))).differentiableWithinAt
  have hqD (x : E) (hx : x ∈ U) : (q x)^2 = D x := by
    have hn : v x ≠ 0 := Complex.slitPlane_ne_zero hx.2
    dsimp [q]
    rw [mul_pow,j2,pow_two,←Complex.exp_add]
    have h : Complex.log (v x) / 2 + Complex.log (v x) / 2 = Complex.log (v x) := by ring
    rw [h,Complex.exp_log hn]
    exact mul_div_cancel₀ _ hD₀
  let r x := (-b x+q x)/(2*a x)
  let s x := (-b x-q x)/(2*a x)
  have hd (x : E) (hx : x ∈ U) : 2*a x ≠ 0 := mul_ne_zero (by norm_num) hx.1
  refine ⟨U,r,s,hU,hx₀,?_,?_,?_⟩
  · simpa only [r,div_eq_mul_inv] using! ((hb.differentiableOn.neg.add hq).mul
      (((differentiableOn_const (2:ℂ)).mul ha.differentiableOn).inv hd))
  · simpa only [s,div_eq_mul_inv] using! ((hb.differentiableOn.neg.sub hq).mul
      (((differentiableOn_const (2:ℂ)).mul ha.differentiableOn).inv hd))
  · intro x hx
    refine ⟨?_,?_,?_⟩
    · intro h
      have h' := (div_left_inj' (hd x hx)).mp h
      have hn : q x ≠ 0 := mul_ne_zero (by dsimp [j]; exact Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
      apply hn
      linear_combination (1/2 : ℂ)*h'
    · change a x*((-b x+q x)/(2*a x))^2+b x*((-b x+q x)/(2*a x))+c x = 0
      have hA : a x ≠ 0 := hx.1
      have hD' : q x^2 = b x ^ 2 - 4*a x*c x := hqD x hx
      field_simp [hA]
      linear_combination hD'
    · change a x*((-b x-q x)/(2*a x))^2+b x*((-b x-q x)/(2*a x))+c x = 0
      have hA : a x ≠ 0 := hx.1
      have hD' : q x^2 = b x ^ 2 - 4*a x*c x := hqD x hx
      field_simp [hA]
      linear_combination hD'

#print axioms holomorphic_two_roots


/-- Rank-one root charts obtained by dividing by a fixed nonzero entry:
the two local factor rays have holomorphic affine coordinates. -/
theorem rank_one_root_factor_chart
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (a b c d : E → ℂ) (U : Set E)
    (ha : DifferentiableOn ℂ a U) (hb : DifferentiableOn ℂ b U)
    (hc : DifferentiableOn ℂ c U)
    (hn : ∀ x ∈ U, a x ≠ 0)
    (hdet : ∀ x ∈ U, a x*d x=b x*c x) :
    ∃ f g : E → ℂ, DifferentiableOn ℂ f U ∧ DifferentiableOn ℂ g U ∧
      ∀ x ∈ U, b x=a x*g x ∧ c x=a x*f x ∧ d x=a x*f x*g x := by
  refine ⟨fun x => c x/a x,fun x => b x/a x,?_,?_,?_⟩
  · simpa only [div_eq_mul_inv] using! hc.mul (ha.inv hn)
  · simpa only [div_eq_mul_inv] using! hb.mul (ha.inv hn)
  intro x hx
  have hax := hn x hx
  refine ⟨?_,?_,?_⟩
  · rw [mul_comm,div_mul_cancel₀ _ hax]
  · rw [mul_comm,div_mul_cancel₀ _ hax]
  · field_simp [hax]
    linear_combination hdet x hx

#print axioms rank_one_root_factor_chart

end SingleCopyGisin.PairPencil

