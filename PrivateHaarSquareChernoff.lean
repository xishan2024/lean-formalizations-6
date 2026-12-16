module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace SingleCopyGisin.Svetlichny.PrivateHaar

noncomputable def gaussianSquareSum (x : Fin n → ℝ) : ℝ := ∑ j, (x j)^2

/-- Exact tensorization of the exponential square moment for any scalar iid law. -/
theorem gaussianSquareSum_exp_factor (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (c : ℝ) (n : ℕ) :
    (∫⁻ x : Fin n → ℝ, ENNReal.ofReal (Real.exp (c * gaussianSquareSum x))
      ∂Measure.pi (fun _ => μ)) =
      (∫⁻ x, ENNReal.ofReal (Real.exp (c * x^2)) ∂μ)^n := by
  induction n with
  | zero => simp [gaussianSquareSum]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) (0 : Fin (n+1))
    have he := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) (0 : Fin (n+1))
    have hsum (x : Fin (n+1) → ℝ) :
        gaussianSquareSum x = ((e x).1)^2 + gaussianSquareSum (e x).2 := by
      rw [gaussianSquareSum, Fin.sum_univ_succAbove _ (0 : Fin (n+1))]
      rfl
    let g (x : ℝ × (Fin n → ℝ)) := ENNReal.ofReal (Real.exp (c * x.1^2)) *
      ENNReal.ofReal (Real.exp (c * gaussianSquareSum x.2))
    have hg (x : Fin (n+1) → ℝ) :
        ENNReal.ofReal (Real.exp (c * gaussianSquareSum x)) = g (e x) := by
      rw [hsum,mul_add,Real.exp_add,ENNReal.ofReal_mul (Real.exp_nonneg _)]
    simp_rw [hg]
    rw [he.lintegral_comp_emb e.measurableEmbedding g]
    unfold g
    have hf₁ : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (c*x^2))) := by fun_prop
    have hf₂ : Measurable (fun x : Fin n → ℝ => ENNReal.ofReal (Real.exp (c*gaussianSquareSum x))) := by
      unfold gaussianSquareSum; fun_prop
    rw [lintegral_prod_mul (μ:=μ) (ν:=Measure.pi (fun _ : Fin n => μ)) hf₁.aemeasurable hf₂.aemeasurable,
      ih,pow_succ, mul_comm]

/-- Upper Chernoff bound with no integrability assumptions beyond existence
    of the nonnegative exponential moment. -/
theorem gaussianSquareSum_upper (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (c t : ℝ) (hc : 0 < c) (n : ℕ) :
    Measure.pi (fun _ : Fin n => μ) {x | t ≤ gaussianSquareSum x} ≤
      (∫⁻ x, ENNReal.ofReal (Real.exp (c * x^2)) ∂μ)^n /
        ENNReal.ofReal (Real.exp (c*t)) := by
  let ν := Measure.pi (fun _ : Fin n => μ)
  have hm₀ : Measurable (fun x : Fin n → ℝ =>
      ENNReal.ofReal (Real.exp (c * gaussianSquareSum x))) := by
    unfold gaussianSquareSum; fun_prop
  have hm := hm₀.aemeasurable (μ := ν)
  have ht : ENNReal.ofReal (Real.exp (c*t)) ≠ 0 := by positivity
  have h := meas_ge_le_lintegral_div hm ht ENNReal.ofReal_ne_top
  rw [gaussianSquareSum_exp_factor] at h
  apply (measure_mono ?_).trans h
  intro x hx
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hx hc.le))

/-- Lower Chernoff bound, using the negative square exponential moment. -/
theorem gaussianSquareSum_lower (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (c t : ℝ) (hc : c < 0) (n : ℕ) :
    Measure.pi (fun _ : Fin n => μ) {x | gaussianSquareSum x ≤ t} ≤
      (∫⁻ x, ENNReal.ofReal (Real.exp (c * x^2)) ∂μ)^n /
        ENNReal.ofReal (Real.exp (c*t)) := by
  let ν := Measure.pi (fun _ : Fin n => μ)
  have hm₀ : Measurable (fun x : Fin n → ℝ =>
      ENNReal.ofReal (Real.exp (c * gaussianSquareSum x))) := by
    unfold gaussianSquareSum; fun_prop
  have hm := hm₀.aemeasurable (μ := ν)
  have ht : ENNReal.ofReal (Real.exp (c*t)) ≠ 0 := by positivity
  have h := meas_ge_le_lintegral_div hm ht ENNReal.ofReal_ne_top
  rw [gaussianSquareSum_exp_factor] at h
  apply (measure_mono ?_).trans h
  intro x hx
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left hx hc.le))

#print axioms gaussianSquareSum_exp_factor
#print axioms gaussianSquareSum_upper
#print axioms gaussianSquareSum_lower

open ProbabilityTheory

theorem realGaussian_square_exp (c : ℝ) (hc : c < 1/2) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (c*x^2)) ∂gaussianReal 0 1) =
      ENNReal.ofReal ((Real.sqrt (1-2*c))⁻¹) := by
  let d : ℝ := (Real.sqrt (2*Real.pi))⁻¹
  have hd : 0 ≤ d := by positivity
  have hcoef : 0 < 1/2 - c := sub_pos.2 hc
  have hprod (x : ℝ) : gaussianPDF 0 1 x * ENNReal.ofReal (Real.exp (c * x^2)) =
      ENNReal.ofReal (d * Real.exp (-(1/2-c)*x^2)) := by
    rw [gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
    congr 1
    simp only [gaussianPDFReal,sub_zero,NNReal.coe_one,mul_one,← mul_assoc,d]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) (by fun_prop)]
  simp_rw [Pi.mul_apply,hprod]
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((integrable_exp_neg_mul_sq hcoef).const_mul d) (Filter.Eventually.of_forall (fun _ => by positivity))]
  rw [integral_const_mul,integral_gaussian]
  have hconst : d * Real.sqrt (Real.pi/(1/2-c)) = (Real.sqrt (1-2*c))⁻¹ := by
    dsimp [d]
    rw [mul_comm,← div_eq_mul_inv,← Real.sqrt_div (by positivity : 0 ≤ Real.pi / (1/2-c))]
    rw [show (Real.pi/(1/2-c))/(2*Real.pi) = (1-2*c)⁻¹ by
      field_simp [ne_of_gt Real.pi_pos,ne_of_gt hcoef] <;> ring, Real.sqrt_inv]
  rw [hconst]

#print axioms realGaussian_square_exp

/-- Standard real χ² upper tail with an explicit dimension-independent base. -/
theorem standard_chiSquare_upper (n : ℕ) :
    Measure.pi (fun _ : Fin n => gaussianReal 0 1)
      {x | 4*(n:ℝ) ≤ gaussianSquareSum x} ≤ ENNReal.ofReal ((3/4 : ℝ)^n) := by
  have h := gaussianSquareSum_upper (gaussianReal 0 1) (1/4) (4*(n:ℝ)) (by norm_num) n
  rw [realGaussian_square_exp _ (by norm_num)] at h
  refine h.trans ?_
  have ha : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have he : 0 < Real.exp 1 := Real.exp_pos _
  have hn : (1/4:ℝ)*(4*(n:ℝ)) = (n:ℝ)*1 := by ring
  have hs : (1-2*(1/4):ℝ) = 2⁻¹ := by norm_num
  rw [hs, Real.sqrt_inv, inv_inv, hn, Real.exp_nat_mul,
    ← ENNReal.ofReal_pow ha.le,
    ← ENNReal.ofReal_div_of_pos (pow_pos he _), ← div_pow]
  apply ENNReal.ofReal_le_ofReal
  apply pow_le_pow_left₀ (by positivity)
  have htwo : (2:ℝ) ≤ Real.exp 1 := by
    have h' := Real.one_add_inv_pow_le_exp (n:=1)
    norm_num at h'
    exact h'
  have hsqrt : Real.sqrt 2 ≤ (3/2:ℝ) := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  exact (div_le_iff₀ he).2 (by linarith)

/-- Standard real χ² lower tail with an explicit dimension-independent base. -/
theorem standard_chiSquare_lower (n : ℕ) :
    Measure.pi (fun _ : Fin n => gaussianReal 0 1)
      {x | gaussianSquareSum x ≤ (n:ℝ)/4} ≤ ENNReal.ofReal ((4/5 : ℝ)^n) := by
  have h := gaussianSquareSum_lower (gaussianReal 0 1) (-1) ((n:ℝ)/4) (by norm_num) n
  rw [realGaussian_square_exp _ (by norm_num)] at h
  refine h.trans ?_
  have ha : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have he : 0 < Real.exp (-1/4) := Real.exp_pos _
  have hn : (-1:ℝ)*((n:ℝ)/4) = (n:ℝ)*(-1/4) := by ring
  have hs : (1-2*(-1):ℝ) = 3 := by norm_num
  rw [hs,hn,Real.exp_nat_mul,
    ← ENNReal.ofReal_pow (inv_nonneg.mpr ha.le),
    ← ENNReal.ofReal_div_of_pos (pow_pos he _), ← div_pow]
  apply ENNReal.ofReal_le_ofReal
  apply pow_le_pow_left₀ (by positivity)
  have hexp : Real.exp (1/4) ≤ (4/3:ℝ) := by
    have h' := Real.exp_bound_div_one_sub_of_interval (x:=1/4) (by norm_num) (by norm_num)
    norm_num at h'; exact h'
  have hsqrt : (5/3:ℝ) ≤ Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  rw [show (-1/4:ℝ) = -(1/4) by ring, Real.exp_neg,div_inv_eq_mul,mul_comm]
  rw [← div_eq_mul_inv]
  exact (div_le_iff₀ ha).2 (by linarith)

#print axioms standard_chiSquare_upper
#print axioms standard_chiSquare_lower

noncomputable def standardGaussianVector (n : ℕ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  (Measure.pi (fun _ : Fin n => gaussianReal 0 1)).map (WithLp.toLp 2)

theorem standardGaussianVector_sqnorm (n : ℕ) :
    standardGaussianVector n {x | 4*(n:ℝ) ≤ ‖x‖^2} ≤ ENNReal.ofReal ((3/4:ℝ)^n) ∧
    standardGaussianVector n {x | ‖x‖^2 ≤ (n:ℝ)/4} ≤ ENNReal.ofReal ((4/5:ℝ)^n) := by
  have h (x : Fin n → ℝ) : ‖WithLp.toLp 2 x‖^2 = gaussianSquareSum x := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [gaussianSquareSum, sq_abs]
  have hu : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | 4*(n:ℝ) ≤ ‖x‖^2} :=
    measurableSet_le measurable_const (by fun_prop)
  have hl : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | ‖x‖^2 ≤ (n:ℝ)/4} :=
    measurableSet_le (by fun_prop) measurable_const
  unfold standardGaussianVector
  rw [Measure.map_apply (WithLp.measurable_toLp _ _) hu,
    Measure.map_apply (WithLp.measurable_toLp _ _) hl]
  simp only [Set.preimage_setOf_eq,h]
  exact ⟨standard_chiSquare_upper _,standard_chiSquare_lower _⟩

#print axioms standardGaussianVector_sqnorm

section ProjectedGaussian

open ProbabilityTheory Module
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem projection_dual_norm (S : Submodule ℝ E) (l : StrongDual ℝ S) :
    ‖l.comp S.orthogonalProjectionOnto‖ = ‖l‖ := by
  have hl : (l.comp S.orthogonalProjectionOnto).comp S.subtypeL = l := by
    ext z
    simp [S.orthogonalProjectionOnto_mem_subspace_eq_self]
  apply le_antisymm
  · exact (l.opNorm_comp_le _).trans (by
       simpa only [mul_one] using mul_le_mul_of_nonneg_left S.orthogonalProjectionOnto_norm_le (norm_nonneg l))
  · calc
      ‖l‖ = ‖(l.comp S.orthogonalProjectionOnto).comp S.subtypeL‖ := by rw [hl]
      _ ≤ ‖l.comp S.orthogonalProjectionOnto‖ * ‖S.subtypeL‖ :=
        (l.comp S.orthogonalProjectionOnto).opNorm_comp_le _
      _ ≤ ‖l.comp S.orthogonalProjectionOnto‖ := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left S.norm_subtypeL_le (norm_nonneg _)

/-- An actual standard real Gaussian remains standard when orthogonally
    projected into a lower-dimensional Hilbert subspace. -/
theorem stdGaussian_orthogonalProjectionOnto (S : Submodule ℝ E) :
    (stdGaussian E).map S.orthogonalProjectionOnto = stdGaussian S := by
  apply Measure.ext_of_charFunDual
  ext l
  rw [charFunDual_map, charFunDual_stdGaussian, charFunDual_stdGaussian, projection_dual_norm]

theorem stdGaussian_sqnorm_tails :
    let n := finrank ℝ E
    stdGaussian E {x | 4*(n:ℝ) ≤ ‖x‖^2} ≤ ENNReal.ofReal ((3/4:ℝ)^n) ∧
      stdGaussian E {x | ‖x‖^2 ≤ (n:ℝ)/4} ≤ ENNReal.ofReal ((4/5:ℝ)^n) := by
  let n := finrank ℝ E
  let f := (stdOrthonormalBasis ℝ E).repr
  have he : (stdGaussian E).map f = standardGaussianVector n := by
    rw [stdGaussian_map, standardGaussianVector, map_pi_eq_stdGaussian]
  have hu : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | 4*(n:ℝ) ≤ ‖x‖^2} :=
    measurableSet_le measurable_const (by fun_prop)
  have hl : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | ‖x‖^2 ≤ (n:ℝ)/4} :=
    measurableSet_le (by fun_prop) measurable_const
  have h := standardGaussianVector_sqnorm n
  rw [← he, Measure.map_apply f.continuous.measurable hu,
    Measure.map_apply f.continuous.measurable hl] at h
  change stdGaussian E {x | 4*(n:ℝ) ≤ ‖f x‖^2} ≤ ENNReal.ofReal ((3/4:ℝ)^n) ∧
    stdGaussian E {x | ‖f x‖^2 ≤ (n:ℝ)/4} ≤ ENNReal.ofReal ((4/5:ℝ)^n) at h
  simpa only [LinearIsometryEquiv.norm_map] using h

/-- Conditional on any fixed oriented first column, the residual norm
    tail is a χ² tail in the dimension of the orthogonal complement. -/
theorem stdGaussian_projection_sqnorm_tails (S : Submodule ℝ E) :
    let n := finrank ℝ S
    stdGaussian E {x | 4*(n:ℝ) ≤ ‖S.orthogonalProjectionOnto x‖^2} ≤ ENNReal.ofReal ((3/4:ℝ)^n) ∧
      stdGaussian E {x | ‖S.orthogonalProjectionOnto x‖^2 ≤ (n:ℝ)/4} ≤ ENNReal.ofReal ((4/5:ℝ)^n) := by
  let n := finrank ℝ S
  have hu : MeasurableSet {x : S | 4*(n:ℝ) ≤ ‖x‖^2} :=
    measurableSet_le measurable_const (by fun_prop)
  have hl : MeasurableSet {x : S | ‖x‖^2 ≤ (n:ℝ)/4} :=
    measurableSet_le (by fun_prop) measurable_const
  have h := stdGaussian_sqnorm_tails (E:=S)
  dsimp only at h
  rw [← stdGaussian_orthogonalProjectionOnto (E:=E) S,
    Measure.map_apply S.orthogonalProjectionOnto.continuous.measurable hu,
    Measure.map_apply S.orthogonalProjectionOnto.continuous.measurable hl] at h
  exact h

#print axioms stdGaussian_orthogonalProjectionOnto
#print axioms stdGaussian_projection_sqnorm_tails
end ProjectedGaussian


section ComplexResidual

open ProbabilityTheory Module
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E]

noncomputable local instance realIPS : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E

noncomputable def residualSpace (u : E) : Submodule ℝ E := ((ℂ ∙ u)ᗮ).restrictScalars ℝ

theorem realProjection_residual (u y : E) (hu : ‖u‖ = 1) :
    ((residualSpace u).orthogonalProjectionOnto y : E) = y - inner ℂ u y • u := by
  let R := residualSpace u
  let r := y - inner ℂ u y • u
  have hnorm : inner ℂ u u = 1 := by simp [inner_self_eq_norm_sq_to_K,hu]
  have hr : r ∈ R := by
    change r ∈ (ℂ ∙ u)ᗮ
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [r,inner_sub_right,inner_smul_right,hu]
  have hc : inner ℂ u y • u ∈ Rᗮ := by
    rw [Submodule.mem_orthogonal]
    intro t ht
    have ht' : inner ℂ t u = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp ht
    rw [real_inner_eq_re_inner ℂ,inner_smul_right,ht',mul_zero]
    rfl
  have hdecomp : y = r + inner ℂ u y • u := by simp only [r,sub_add_cancel]
  change (R.orthogonalProjectionOnto y : E) = r
  rw [hdecomp,map_add,Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal hc,add_zero]
  exact congrArg Subtype.val (R.orthogonalProjectionOnto_mem_subspace_eq_self ⟨r,hr⟩)

theorem residualSpace_finrank (u : E) (hu : u ≠ 0) :
    finrank ℝ (residualSpace u) = 2*(finrank ℂ E - 1) := by
  change finrank ℝ ↥((ℂ ∙ u)ᗮ) = _
  rw [finrank_real_of_complex]
  have he := (ℂ ∙ u).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hu] at he
  omega

theorem standardComplexGaussian_residual_lower (u : E) (hu : ‖u‖ = 1) :
    let k := 2*(finrank ℂ E - 1)
    stdGaussian E {y | ‖y - inner ℂ u y • u‖ ^ 2 ≤ (k:ℝ)/4} ≤
      ENNReal.ofReal ((4/5 : ℝ)^k) := by
  let R := residualSpace u
  have h := (stdGaussian_projection_sqnorm_tails R).2
  have hn : u ≠ 0 := by intro e; simp [e] at hu
  have hR : finrank ℝ R = 2*(finrank ℂ E - 1) := residualSpace_finrank u hn
  have hnorm (y : E) : ‖R.orthogonalProjectionOnto y‖ = ‖y - inner ℂ u y • u‖ :=
    congrArg norm (realProjection_residual u y hu)
  simpa only [hnorm,hR] using h

#print axioms realProjection_residual
#print axioms standardComplexGaussian_residual_lower

/-- The actual Gaussian two-column QR good-norm event, expressed through
    its three failure modes. No score-concentration inequality is claimed. -/
theorem standardComplexGaussian_qr_bad_norm_pair :
    let n := 2 * finrank ℂ E
    let k := 2 * (finrank ℂ E - 1)
    let μ := stdGaussian E
    let unitCol (x : E) := (((‖x‖⁻¹ : ℝ) : ℂ) • x)
    μ.prod μ
      ({p : E × E | ‖p.1‖^2 ≤ (n:ℝ)/4} ∪
       {p : E × E | 4*(n:ℝ) ≤ ‖p.2‖^2} ∪
       {p : E × E | p.1 ≠ 0 ∧ ‖p.2 - inner ℂ (unitCol p.1) p.2 • unitCol p.1‖^2 ≤ (k:ℝ)/4})
      ≤ ENNReal.ofReal ((4/5 : ℝ)^n) +
          ENNReal.ofReal ((3/4 : ℝ)^n) + ENNReal.ofReal ((4/5 : ℝ)^k) := by
  let n := 2 * finrank ℂ E
  let k := 2 * (finrank ℂ E - 1)
  let μ := stdGaussian E
  let unitCol (x : E) := (((‖x‖⁻¹ : ℝ) : ℂ) • x)
  let X : Set E := {x | ‖x‖^2 ≤ (n:ℝ)/4}
  let Y : Set E := {y | 4*(n:ℝ) ≤ ‖y‖^2}
  let Z : Set (E × E) := {p | p.1 ≠ 0 ∧
      ‖p.2 - inner ℂ (unitCol p.1) p.2 • unitCol p.1‖^2 ≤ (k:ℝ)/4}
  let A : Set (E×E) := {p | ‖p.1‖^2 ≤ (n:ℝ)/4}
  let B : Set (E×E) := {p | 4*(n:ℝ) ≤ ‖p.2‖^2}
  change μ.prod μ (A ∪ B ∪ Z) ≤ _
  have hX : A = X ×ˢ Set.univ := by ext p; simp [A,X]
  have hY : B = Set.univ ×ˢ Y := by ext p; simp [B,Y]
  rw [hX,hY]
  have ht := stdGaussian_sqnorm_tails (E:=E)
  dsimp only at ht
  rw [finrank_real_of_complex] at ht
  have hz : MeasurableSet Z := by
    have hu : Measurable unitCol := by
      unfold unitCol
      fun_prop
    have hres : Measurable (fun p : E×E => ‖p.2 - inner ℂ (unitCol p.1) p.2 • unitCol p.1‖^2) := by fun_prop
    exact ((measurableSet_eq_fun measurable_fst measurable_const).compl).inter
      (measurableSet_le hres measurable_const)
  have hn (x : E) (hx : x ≠ 0) : ‖unitCol x‖ = 1 := by
    have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    dsimp [unitCol]
    rw [norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),inv_mul_cancel₀ hnx]
  have hs (x : E) : μ (Prod.mk x ⁻¹' Z) ≤ ENNReal.ofReal ((4/5 : ℝ)^k) := by
    by_cases hx : x = 0
    · simp [Z,hx]
    · simpa [Z,hx,k,μ] using standardComplexGaussian_residual_lower (unitCol x) (hn x hx)
  have hZ : μ.prod μ Z ≤ ENNReal.ofReal ((4/5 : ℝ)^k) := by
    rw [Measure.prod_apply hz]
    exact (lintegral_mono hs).trans_eq (by simp [μ])
  calc
    _ ≤ μ.prod μ ((X ×ˢ Set.univ) ∪ (Set.univ ×ˢ Y)) + μ.prod μ Z := measure_union_le _ _
    _ ≤ (μ.prod μ (X ×ˢ Set.univ) + μ.prod μ (Set.univ ×ˢ Y)) + μ.prod μ Z :=
      add_le_add (measure_union_le _ _) le_rfl
    _ ≤ _ := by
      rw [Measure.prod_prod,Measure.prod_prod]
      simp only [measure_univ,mul_one,one_mul]
      exact add_le_add (add_le_add ht.2 ht.1) hZ

#print axioms standardComplexGaussian_qr_bad_norm_pair
end ComplexResidual

end SingleCopyGisin.Svetlichny.PrivateHaar



