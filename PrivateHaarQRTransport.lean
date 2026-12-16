module

public import PrivateHaarCompactUnitary
public import PrivateHaarQRStability
public import PrivateHaarInvariantInput
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

@[expose] public section
namespace SingleCopyGisin.Svetlichny.PrivateHaar
open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace
attribute [local instance] unitaryMeasurableSpace unitaryBorelSpace unitaryCompactSpace

section GaussianQR
variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "V" => EuclideanSpace ℂ n
noncomputable local instance : InnerProductSpace ℝ V := InnerProductSpace.rclikeToReal ℂ V

noncomputable def unitaryGaussianPair : Measure (V × V) :=
  (stdGaussian V).prod (stdGaussian V)

noncomputable def pairUnitary (U : Matrix.unitaryGroup n ℂ) : V × V → V × V :=
  Prod.map (unitaryEuclideanIso U) (unitaryEuclideanIso U)

theorem pairUnitary_preserving (U : Matrix.unitaryGroup n ℂ) :
    MeasurePreserving (pairUnitary U) (unitaryGaussianPair (n:=n)) unitaryGaussianPair := by
  have hU := (unitaryEuclideanIso U).continuous.measurable
  have hm : (stdGaussian V).map (unitaryEuclideanIso U) = stdGaussian V :=
    stdGaussian_map (show V ≃ₗᵢ[ℝ] V from
      ⟨(unitaryEuclideanIso U).toLinearEquiv.restrictScalars ℝ, (unitaryEuclideanIso U).norm_map⟩)
  refine ⟨(hU.comp measurable_fst).prodMk (hU.comp measurable_snd), ?_⟩
  unfold unitaryGaussianPair pairUnitary
  rw [← Measure.map_prod_map _ _ hU hU,hm]

noncomputable instance unitaryFrameAction : MulAction (Matrix.unitaryGroup n ℂ) (Fin 2 → V) where
  smul U v i := unitaryEuclideanIso U (v i)
  one_smul v := funext (fun i => unitaryEuclideanIso_one (v i))
  mul_smul U W v := funext (fun i => unitaryEuclideanIso_mul U W (v i))

theorem measurable_unitaryFrameAction :
    Measurable (fun p : Matrix.unitaryGroup n ℂ × (Fin 2 → V) => p.1 • p.2) := by
  apply measurable_pi_lambda
  intro i
  exact unitaryEuclideanIso_jointContinuous.measurable.comp
    (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))

theorem measurable_qrPair : Measurable (qrPair : V × V → Fin 2 → V) := by
  have hn : Measurable (qrNormalize : V → V) :=
    (Complex.continuous_ofReal.measurable.comp (measurable_inv.comp continuous_norm.measurable)).smul measurable_id
  have hr : Measurable fun p : V × V => qrResidue p.1 p.2 := by unfold qrResidue; fun_prop
  apply measurable_pi_lambda
  intro i
  fin_cases i
  · exact hn.comp measurable_fst
  · exact hn.comp (hr.comp ((hn.comp measurable_fst).prodMk measurable_snd))

theorem unitaryGaussianPair_restrict_qr_map
    [Nonempty n] (j : Fin 2 ↪ n) (S : Set (V × V))
    (hS : MeasurableSet S) (hp : unitaryGaussianPair S ≠ 0)
    (hS_inv : ∀ U : Matrix.unitaryGroup n ℂ, pairUnitary U ⁻¹' S = S)
    (hS_rank : ∀ p ∈ S, p.1 ≠ 0 ∧ qrResidue (qrNormalize p.1) p.2 ≠ 0) :
    Measure.map qrPair ((unitaryGaussianPair S)⁻¹ • (unitaryGaussianPair.restrict S)) =
      Measure.map (fun U : Matrix.unitaryGroup n ℂ => U • (EuclideanSpace.basisFun n ℂ ∘ j))
        (unitaryHaar (n:=n)) := by
  let γ : Measure (V × V) := unitaryGaussianPair
  let ν := (γ S)⁻¹ • (γ.restrict S)
  let x₀ : Fin 2 → V := EuclideanSpace.basisFun n ℂ ∘ j
  haveI : IsProbabilityMeasure γ := by dsimp [γ,unitaryGaussianPair]; infer_instance
  haveI : IsProbabilityMeasure ν := by
    constructor
    change (γ S)⁻¹ * (γ.restrict S) Set.univ = 1
    rw [Measure.restrict_apply_univ, ENNReal.inv_mul_cancel hp (measure_ne_top _ _)]
  haveI : IsProbabilityMeasure (unitaryHaar (n:=n)) := unitaryHaar_probability
  haveI : (unitaryHaar (n:=n)).IsMulRightInvariant := unitaryHaar_rightInvariant
  apply invariantInput_pushforward_eq_haar (unitaryHaar (n:=n)) ν x₀ pairUnitary qrPair
  · intro U
    have hU := pairUnitary_preserving U
    refine ⟨hU.measurable, ?_⟩
    change ((γ S)⁻¹ • (γ.restrict S)).map (pairUnitary U) = _
    rw [Measure.map_smul, ← hS_inv U, ← Measure.restrict_map hU.measurable hS, hU.map_eq, hS_inv U]
    exact hU.measurable.aemeasurable
  · exact measurable_qrPair
  · exact measurable_unitaryFrameAction
  · intro U p
    exact funext (qrPair_iso (unitaryEuclideanIso U) p)
  · have ht : ∀ᵐ p ∂γ.restrict S, p ∈ S := ae_restrict_mem hS
    have hν : ν ≪ γ.restrict S := Measure.smul_absolutelyContinuous
    filter_upwards [hν.ae_le ht] with p hp'
    obtain ⟨U,hU⟩ := unitary_twoFrame_transitive j (qrPair p)
      (qrPair_orthonormal p (hS_rank p hp').1 (hS_rank p hp').2)
    exact ⟨U, funext hU⟩

#print axioms unitaryGaussianPair_restrict_qr_map

/-- Actual Gaussian good region for QR: a large enough first column, a
    bounded second column, and an adequately large orthogonal residual. -/
def gaussianQRGood (a b T : ℝ) : Set (V × V) :=
  {p | a ≤ ‖p.1‖ ∧ ‖p.2‖ ≤ T ∧ b ≤ ‖qrResidue (qrNormalize p.1) p.2‖}

theorem gaussianQRGood_measurable (a b T : ℝ) : MeasurableSet (gaussianQRGood (n:=n) a b T) := by
  have hn : Measurable (qrNormalize : V → V) :=
    (Complex.continuous_ofReal.measurable.comp (measurable_inv.comp continuous_norm.measurable)).smul measurable_id
  have hh : Measurable fun p : V × V => ‖qrResidue (qrNormalize p.1) p.2‖ := by
    unfold qrResidue
    fun_prop
  exact (measurableSet_le measurable_const (continuous_norm.measurable.comp measurable_fst)).inter
    ((measurableSet_le (continuous_norm.measurable.comp measurable_snd) measurable_const).inter
    (measurableSet_le measurable_const hh))

theorem gaussianQRGood_invariant (a b T : ℝ) (U : Matrix.unitaryGroup n ℂ) :
    pairUnitary U ⁻¹' gaussianQRGood a b T = gaussianQRGood a b T := by
  ext p
  change (a ≤ ‖unitaryEuclideanIso U p.1‖ ∧ ‖unitaryEuclideanIso U p.2‖ ≤ T ∧
    b ≤ ‖qrResidue (qrNormalize (unitaryEuclideanIso U p.1)) (unitaryEuclideanIso U p.2)‖) ↔ _
  simp only [qrNormalize_iso, qrResidue_iso, LinearIsometryEquiv.norm_map]
  rfl

theorem gaussianQRGood_rank {a b T : ℝ} (ha : 0 < a) (hb : 0 < b) (p : V × V)
    (hp : p ∈ gaussianQRGood a b T) : p.1 ≠ 0 ∧ qrResidue (qrNormalize p.1) p.2 ≠ 0 :=
  ⟨norm_pos_iff.mp (ha.trans_le hp.1), norm_pos_iff.mp (hb.trans_le hp.2.2)⟩

theorem unitaryGaussianPair_good_qr_map
    [Nonempty n] (j : Fin 2 ↪ n) {a b T : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp : unitaryGaussianPair (gaussianQRGood (n:=n) a b T) ≠ 0) :
    let S := gaussianQRGood (n:=n) a b T
    Measure.map qrPair ((unitaryGaussianPair S)⁻¹ • (unitaryGaussianPair.restrict S)) =
      Measure.map (fun U : Matrix.unitaryGroup n ℂ => U • (EuclideanSpace.basisFun n ℂ ∘ j))
        (unitaryHaar (n:=n)) :=
  unitaryGaussianPair_restrict_qr_map j _ (gaussianQRGood_measurable a b T) hp
    (gaussianQRGood_invariant a b T) (gaussianQRGood_rank ha hb)

#print axioms unitaryGaussianPair_good_qr_map

end GaussianQR
end SingleCopyGisin.Svetlichny.PrivateHaar
