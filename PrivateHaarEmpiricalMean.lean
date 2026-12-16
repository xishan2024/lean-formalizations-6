module

public import PrivateHaarEmpiricalTail
public import Mathlib.Logic.Equiv.Sum

@[expose] public section

namespace SingleCopyGisin.Svetlichny.PrivateHaar
open MeasureTheory
open scoped InnerProductSpace Matrix
attribute [local instance] unitaryMeasurableSpace unitaryBorelSpace unitaryCompactSpace unitaryMatContinuousInv unitaryMatTopologicalGroup

section Relabel
variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- Relabel and transpose a square unitary matrix. Transpose intentionally
    reverses multiplication, converting the rows in the moment lemma into
    the columns in the encoder. -/
noncomputable def haarTransposeRelabel (e : m ≃ n) (U : Matrix.unitaryGroup n ℂ) :
    Matrix.unitaryGroup m ℂ := by
  refine ⟨(U.valᵀ).submatrix e e, Matrix.mem_unitaryGroup_iff.mpr ?_⟩
  have hU := Matrix.mem_unitaryGroup_iff.mp
    (Matrix.transpose_mem_unitaryGroup_iff.mpr U.property)
  change U.valᵀ.submatrix e e * star (U.valᵀ.submatrix e e) = 1
  rw [show star (U.valᵀ.submatrix e e) = (star U.valᵀ).submatrix e e by rfl,
    Matrix.submatrix_mul_equiv, hU, Matrix.submatrix_one_equiv]

@[simp] theorem haarTransposeRelabel_apply
    (e : m ≃ n) (U : Matrix.unitaryGroup n ℂ) (i j : m) :
    (haarTransposeRelabel e U).val i j = U.val (e j) (e i) := rfl

theorem haarTransposeRelabel_continuous (e : m ≃ n) :
    Continuous (haarTransposeRelabel e : Matrix.unitaryGroup n ℂ → _) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  change Continuous (fun U : Matrix.unitaryGroup n ℂ => U.val (e j) (e i))
  exact (continuous_apply (e i)).comp ((continuous_apply (e j)).comp continuous_subtype_val)

theorem haarTransposeRelabel_mul (e : m ≃ n) (U W : Matrix.unitaryGroup n ℂ) :
    haarTransposeRelabel e (U*W) = haarTransposeRelabel e W * haarTransposeRelabel e U := by
  apply Subtype.ext
  change ((U.val*W.val)ᵀ).submatrix e e =
    (W.valᵀ).submatrix e e * U.valᵀ.submatrix e e
  rw [Matrix.submatrix_mul_equiv,Matrix.transpose_mul]

theorem haarTransposeRelabel_surjective (e : m ≃ n) :
    Function.Surjective (haarTransposeRelabel e) := by
  intro W
  refine ⟨haarTransposeRelabel e.symm W,?_⟩
  apply Subtype.ext
  ext i j
  simp

theorem measurePreserving_haarTransposeRelabel (e : m ≃ n) :
    MeasurePreserving (haarTransposeRelabel e) (unitaryHaar (n:=n)) (unitaryHaar (n:=m)) := by
  let μ := unitaryHaar (n:=n)
  let ν := unitaryHaar (n:=m)
  let T := haarTransposeRelabel e
  have hT : Measurable T := (haarTransposeRelabel_continuous e).measurable
  haveI : IsProbabilityMeasure μ := unitaryHaar_probability
  haveI : IsProbabilityMeasure ν := unitaryHaar_probability
  haveI : IsProbabilityMeasure (μ.map T) := ⟨by rw [Measure.map_apply hT MeasurableSet.univ]; simp⟩
  haveI : ν.IsHaarMeasure := unitaryHaar_isHaar
  haveI : μ.IsMulRightInvariant := unitaryHaar_rightInvariant
  haveI : (μ.map T).IsMulLeftInvariant := by
    constructor
    intro W
    obtain ⟨U,rfl⟩ := haarTransposeRelabel_surjective e W
    rw [Measure.map_map (measurable_const_mul (T U)) hT]
    have heq : (fun V => T U * T V) = T ∘ (· * U) :=
      funext (fun V => (haarTransposeRelabel_mul e V U).symm)
    change μ.map (fun V => T U * T V) = _
    rw [heq]
    rw [← Measure.map_map hT (measurable_mul_const U), (measurePreserving_mul_right μ U).map_eq]
  have hEq := Measure.isMulInvariant_eq_smul_of_compactSpace (μ.map T) ν
  have hc := congrArg (fun η : Measure (Matrix.unitaryGroup m ℂ) => η Set.univ) hEq
  simp only [measure_univ, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, mul_one, ENNReal.one_eq_coe] at hc
  have hc' : (μ.map T).haarScalarFactor ν = 1 := hc.symm
  refine ⟨hT,?_⟩
  change μ.map T = ν
  rw [hEq,hc',one_smul]

#print axioms measurePreserving_haarTransposeRelabel
end Relabel

section ExactMean
variable {d n : ℕ} [hd0 : NeZero d] [NeZero n]
variable {R : Type} [Fintype R] {S : R → Vec → Prop} {L : ℝ}
local notation "Z" => Word (triple d)

noncomputable def haarPairRelabel {α : Type*} (j : Fin 2 ↪ α) :
    Fin 2 ⊕ {z : α // z ∉ Set.range j} ≃ α := by
  classical
  exact (Equiv.sumCongr (Equiv.ofInjective j j.injective) (Equiv.refl _)).trans
    (Equiv.sumCompl (fun z => z ∈ Set.range j))

@[simp] theorem haarPairRelabel_inl {α : Type*} (j : Fin 2 ↪ α) (i : Fin 2) :
    haarPairRelabel j (Sum.inl i) = j i := rfl

theorem haarFrame_entry {α : Type*} [Fintype α] [DecidableEq α]
    (j : Fin 2 ↪ α) (U : Matrix.unitaryGroup α ℂ) (i : Fin 2) (z : α) :
    ((U • (EuclideanSpace.basisFun α ℂ ∘ j)) i).ofLp z = U.val z (j i) := by
  change (unitaryEuclideanIso U (EuclideanSpace.basisFun α ℂ (j i))).ofLp z = _
  rw [unitaryEuclideanIso_apply, EuclideanSpace.basisFun_apply]
  change (U.val *ᵥ Pi.single (j i) (1:ℂ)) z = _
  rw [Matrix.mulVec_single_one]
  rfl

theorem haarTwoProjected_relabeled {α : Type*} [Fintype α] [DecidableEq α]
    (j : Fin 2 ↪ α) (u : α → ℂ) (U : Matrix.unitaryGroup α ℂ) :
    twoProjected (u ∘ haarPairRelabel j) (haarTransposeRelabel (haarPairRelabel j) U) =
      fun i => ∑ z, u z * ((U • (EuclideanSpace.basisFun α ℂ ∘ j)) i).ofLp z := by
  classical
  funext i
  simp only [haarFrame_entry]
  change (∑ z, (haarTransposeRelabel (haarPairRelabel j) U).val (Sum.inl i) z *
    u (haarPairRelabel j z)) = _
  simp only [haarTransposeRelabel_apply, haarPairRelabel_inl, mul_comm (U.val _ _)]
  exact (haarPairRelabel j).sum_comp (fun z => u z * U.val z (j i))

include hd0 in theorem frameRawScore_haar_mean (F : Tests S) (hr : F.Regular L) (i : R)
    (s : TripleSample d n) (j : Fin 2 ↪ Z) :
    (∫ U : Matrix.unitaryGroup Z ℂ,
      frameRawScore F i s (U • (EuclideanSpace.basisFun Z ℂ ∘ j)) ∂unitaryHaar) =
      haarSphereMean F i := by
  classical
  let β := {z : Z // z ∉ Set.range j}
  let e : Fin 2 ⊕ β ≃ Z := haarPairRelabel j
  let μ := unitaryHaar (n:=Z)
  let ν := unitaryHaar (n:=Fin 2 ⊕ β)
  haveI : IsProbabilityMeasure μ := unitaryHaar_probability
  let u (x : Fin 3 → Fin n) := productRay (Distribution.select s x)
  let g (x : Fin 3 → Fin n) (U : Matrix.unitaryGroup Z ℂ) :=
    moment (F.f i) fun j' => ∑ z, u x z * ((U • (EuclideanSpace.basisFun Z ℂ ∘ j)) j').ofLp z
  have hrel (x : Fin 3 → Fin n) (U : Matrix.unitaryGroup Z ℂ) :
      g x U = moment (F.f i) (twoProjected (u x ∘ e) (haarTransposeRelabel e U)) := by
    rw [haarTwoProjected_relabeled]
  have hh (x : Fin 3 → Fin n) : Continuous (g x) := by
    rw [show g x = (fun U => moment (F.f i) (twoProjected (u x ∘ e) (haarTransposeRelabel e U))) from funext (hrel x)]
    exact (regular_moment_continuous F hr i).comp ((twoProjected_continuous _).comp
      (haarTransposeRelabel_continuous e))
  have hE (x : Fin 3 → Fin n) : (∑ z : Fin 2 ⊕ β, ‖(u x ∘ e) z‖^2) = 1 := by
    rw [show (∑ z : Fin 2 ⊕ β, ‖(u x ∘ e) z‖^2) = ∑ z : Z, ‖u x z‖^2 from e.sum_comp (fun z => ‖u x z‖^2)]
    exact productRay_unit _
  have hC : (Fintype.card (Fin 2 ⊕ β) : ℝ) = (d:ℝ)^3 := by
    rw [Fintype.card_congr e]
    simp [Word,triple]
  have hmoment (x : Fin 3 → Fin n) : (∫ U, g x U ∂μ) = (haarSphereMean F i)/(d:ℝ)^3 := by
    simp_rw [hrel]
    let f (Q : Matrix.unitaryGroup (Fin 2 ⊕ β) ℂ) := moment (F.f i) (twoProjected (u x ∘ e) Q)
    have hf : Measurable f := ((regular_moment_continuous F hr i).comp (twoProjected_continuous _)).measurable
    have hPres := measurePreserving_haarTransposeRelabel e
    have hmap := integral_map hPres.measurable.aemeasurable (f:=f)
      (hf.aestronglyMeasurable (μ:=μ.map (haarTransposeRelabel e)))
    rw [hPres.map_eq] at hmap
    change (∫ U, f (haarTransposeRelabel e U) ∂μ) = _
    rw [← hmap,haarFull_actual_moment _ F hr i,hE,hC]
    unfold haarSphereMean
    ring
  let P := Distribution.uniform (Fin 3 → Fin n)
  change (∫ U, ∑ x, P.p x * ((d:ℝ)^3 * g x U) ∂μ) = _
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul, hmoment, ← mul_assoc]
    have hd : ((d:ℝ)^3) ≠ 0 := pow_ne_zero _ (by exact_mod_cast NeZero.ne d)
    simp_rw [mul_assoc, mul_div_cancel₀ _ hd, ← Finset.sum_mul, P.total, one_mul]
  · intro x _
    exact (((hh x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _).const_mul _

#print axioms frameRawScore_haar_mean

theorem haarFrame_orthonormal {α : Type*} [Fintype α] [DecidableEq α]
    (j : Fin 2 ↪ α) (U : Matrix.unitaryGroup α ℂ) :
    Orthonormal ℂ (U • (EuclideanSpace.basisFun α ℂ ∘ j)) := by
  change Orthonormal ℂ ((unitaryEuclideanIso U) ∘ (EuclideanSpace.basisFun α ℂ ∘ j))
  exact (unitaryEuclideanIso U).toLinearIsometry.orthonormal_comp_iff.2
    ((EuclideanSpace.basisFun α ℂ).orthonormal.comp _ j.injective)

#print axioms haarFrame_orthonormal

end ExactMean

end SingleCopyGisin.Svetlichny.PrivateHaar
