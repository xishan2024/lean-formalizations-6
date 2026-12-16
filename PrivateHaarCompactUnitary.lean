module

public import Mathlib.LinearAlgebra.UnitaryGroup
public import SvetlichnyProjection
public import SvetlichnyOrbit
public import Mathlib.Data.Matrix.Block
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.Algebra.Star
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Unique
@[expose] public section

open MeasureTheory
open scoped Matrix

open Set
namespace SingleCopyGisin.Svetlichny.PrivateHaar

variable {n : Type*} [Fintype n] [DecidableEq n]

local instance unitaryMatContinuousInv : ContinuousInv (Matrix.unitaryGroup n ℂ) where
  continuous_inv := continuous_induced_rng.mpr continuous_subtype_val.star

local instance unitaryMatTopologicalGroup : IsTopologicalGroup (Matrix.unitaryGroup n ℂ) where

theorem unitary_entry_norm_le_one (U : Matrix.unitaryGroup n ℂ) (i j : n) :
    ‖U i j‖ ≤ 1 := by
  have h := congrArg (fun M : Matrix n n ℂ => M i i) ((Matrix.mem_unitaryGroup_iff).1 U.property)
  have hs : (∑ k : n, ‖U i k‖ ^ 2) = (1:ℝ) := by
    apply Complex.ofReal_injective
    simpa only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply_eq, Complex.star_def, Complex.ofReal_sum, Complex.sq_norm, ← Complex.mul_conj, Complex.ofReal_one] using h
  have hz := Finset.single_le_sum (f := fun k : n => ‖U i k‖ ^ 2)
    (fun k _ => sq_nonneg ‖U i k‖) (Finset.mem_univ j)
  rw [hs] at hz
  nlinarith [norm_nonneg (U i j)]

theorem unitary_compact_set : IsCompact (Matrix.unitaryGroup n ℂ : Set (Matrix n n ℂ)) := by
  have hclosed : IsClosed (Matrix.unitaryGroup n ℂ : Set (Matrix n n ℂ)) := by
    have h : (Matrix.unitaryGroup n ℂ : Set (Matrix n n ℂ)) = { A | A * star A = 1 } := by
      ext A
      exact Matrix.mem_unitaryGroup_iff
    rw [h]
    exact isClosed_eq (continuous_id.mul continuous_id.star) continuous_const
  let disk : Set ℂ := Metric.closedBall 0 1
  have hdisk : IsCompact disk := isCompact_closedBall _ _
  let box : Set (Matrix n n ℂ) := Set.pi Set.univ (fun _ => Set.pi Set.univ (fun _ => disk))
  have hbox : IsCompact box := isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => hdisk))
  refine hbox.of_isClosed_subset hclosed ?_
  intro A hA
  have H (i j : n) : ‖A i j‖ ≤ 1 := unitary_entry_norm_le_one ⟨A,hA⟩ i j
  change A ∈ Set.pi Set.univ (fun _ : n => Set.pi Set.univ (fun _ : n => disk))
  intro i _ j _
  exact Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using H i j)

local instance unitaryCompactSpace : CompactSpace (Matrix.unitaryGroup n ℂ) :=
  isCompact_iff_compactSpace.1 unitary_compact_set

noncomputable local instance unitaryMeasurableSpace : MeasurableSpace (Matrix.unitaryGroup n ℂ) := borel _
local instance unitaryBorelSpace : BorelSpace (Matrix.unitaryGroup n ℂ) := ⟨rfl⟩

noncomputable def unitaryHaar : Measure (Matrix.unitaryGroup n ℂ) :=
  Measure.haarMeasure (⟨⟨univ, isCompact_univ⟩, by simp⟩ : TopologicalSpace.PositiveCompacts _)

theorem unitaryHaar_probability : IsProbabilityMeasure (unitaryHaar (n := n)) where
  measure_univ := Measure.haarMeasure_self

theorem unitaryHaar_isHaar : (unitaryHaar (n := n)).IsHaarMeasure :=
  Measure.isHaarMeasure_haarMeasure _

#print axioms unitaryHaar_probability
#print axioms unitaryHaar_isHaar
#print axioms unitary_compact_set

noncomputable def permUnitary (σ : Equiv.Perm n) : Matrix.unitaryGroup n ℂ := by
  classical
  let A : Matrix n n ℂ := fun i j => if σ i = j then 1 else 0
  refine ⟨A, Matrix.mem_unitaryGroup_iff.mpr ?_⟩
  ext i j
  rw [Matrix.mul_apply, Matrix.star_eq_conjTranspose]
  simp only [Matrix.conjTranspose_apply, A, apply_ite, star_one, star_zero]
  rw [Finset.sum_eq_single (σ i)]
  · change (if σ i = σ i then (1:ℂ) else 0) * star (if σ j = σ i then (1:ℂ) else 0) = _
    by_cases h : i=j
    · subst j; simp
    · have hs : σ j ≠ σ i := fun he => h (σ.injective he).symm
      simp [hs,h,Matrix.one_apply]
  · intro k _ hki
    simp [Ne.symm hki]
  · simp

theorem permUnitary_mulVec (σ : Equiv.Perm n) (u : n → ℂ) (i : n) :
    ((permUnitary σ : Matrix n n ℂ) *ᵥ u) i = u (σ i) := by
  classical
  change (∑ k : n, (if σ i = k then (1:ℂ) else 0)*u k) = _
  rw [Finset.sum_eq_single (σ i)]
  · simp
  · intro k _ hki
    simp [Ne.symm hki]
  · simp

theorem unitary_energy (U : Matrix.unitaryGroup n ℂ) (u : n → ℂ) :
    (∑ i, ‖(U.val *ᵥ u) i‖^2) = ∑ i, ‖u i‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
  change star (U.val *ᵥ u) ⬝ᵥ (U.val *ᵥ u) = star u ⬝ᵥ u
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec _ U.val u, Matrix.vecMul_vecMul, ← Matrix.star_eq_conjTranspose, U.property.1, Matrix.vecMul_one]

theorem unitaryHaar_coordinate_energy (u : n → ℂ) (i : n) :
    (∫ U, ‖(U.val *ᵥ u) i‖^2 ∂unitaryHaar) =
      (∑ j, ‖u j‖^2) / (Fintype.card n : ℝ) := by
  let μ := unitaryHaar (n := n)
  letI : IsProbabilityMeasure μ := unitaryHaar_probability
  letI : μ.IsHaarMeasure := unitaryHaar_isHaar
  let f (j : n) (U : Matrix.unitaryGroup n ℂ) := ‖(U.val *ᵥ u) j‖^2
  have hcont (j : n) : Continuous (f j) := by
    dsimp [f]
    have hU : Continuous (fun U : Matrix.unitaryGroup n ℂ => U.val) := continuous_subtype_val
    have hentry (k : n) : Continuous (fun U : Matrix.unitaryGroup n ℂ => U.val j k) :=
      (continuous_apply k).comp ((continuous_apply j).comp hU)
    change Continuous (fun U : Matrix.unitaryGroup n ℂ => ‖∑ k, U.val j k * u k‖^2)
    exact (continuous_finsetSum _ (fun k _ => (hentry k).mul continuous_const)).norm.pow 2
  have hf (j : n) : Integrable (f j) μ := by
    apply (hcont j).integrable_of_hasCompactSupport
    exact HasCompactSupport.of_compactSpace (f j)
  have hs (j : n) : (∫ U, f j U ∂μ) = ∫ U, f i U ∂μ := by
    have h := integral_mul_left_eq_self (μ:=μ) (f i) (permUnitary (Equiv.swap i j))
    have hh (U : Matrix.unitaryGroup n ℂ) :
        f i (permUnitary (Equiv.swap i j) * U) = f j U := by
      change ‖(((permUnitary (Equiv.swap i j)).val * U.val) *ᵥ u) i‖^2 = ‖(U.val *ᵥ u) j‖^2
      rw [← Matrix.mulVec_mulVec, permUnitary_mulVec, Equiv.swap_apply_left]
    simpa only [hh] using h
  have hsum : (∫ U, ∑ j, f j U ∂μ) = (Fintype.card n : ℝ) * (∫ U, f i U ∂μ) := by
    rw [integral_finset_sum _ (fun j _ => hf j)]
    simp_rw [hs]
    simp
  have hE (U : Matrix.unitaryGroup n ℂ) : ∑ j, f j U = ∑ j, ‖u j‖^2 := unitary_energy U u
  simp_rw [hE] at hsum
  simp at hsum
  have hp : (0:ℝ) < Fintype.card n := by
    haveI : Nonempty n := ⟨i⟩
    exact_mod_cast Fintype.card_pos
  exact (eq_div_iff hp.ne').mpr (by simpa [mul_comm] using hsum.symm)

#print axioms unitaryHaar_coordinate_energy

theorem unitaryHaar_rightInvariant : (unitaryHaar (n := n)).IsMulRightInvariant where
  map_mul_right_eq_self g := by
    let μ := unitaryHaar (n := n)
    let ν := Measure.map (· * g) μ
    letI : μ.IsHaarMeasure := unitaryHaar_isHaar
    letI : IsProbabilityMeasure μ := unitaryHaar_probability
    letI : ν.IsHaarMeasure := Measure.isHaarMeasure_map_mul_right μ g
    have hn : ν univ = 1 := by
      change Measure.map (· * g) μ univ = 1
      have hMeas : Measurable (fun x : Matrix.unitaryGroup n ℂ => x * g) := measurable_id.mul_const _
      rw [Measure.map_apply hMeas MeasurableSet.univ, Set.preimage_univ]
      exact measure_univ
    letI : IsProbabilityMeasure ν := ⟨hn⟩
    letI : SecondCountableTopology (Matrix n n ℂ) := inferInstanceAs (SecondCountableTopology (n → n → ℂ))
    letI : SecondCountableTopology (Matrix.unitaryGroup n ℂ) :=
      (Topology.IsInducing.subtypeVal (t := (Matrix.unitaryGroup n ℂ : Set (Matrix n n ℂ)))).secondCountableTopology
    change ν = μ
    exact ((Measure.haarMeasure_eq_iff (⟨⟨univ, isCompact_univ⟩, by simp⟩ : TopologicalSpace.PositiveCompacts _) ν).2 hn).symm

#print axioms unitaryHaar_rightInvariant

/-- For each normalized qubit, the explicit orthogonal second column completes it to U(2). -/
noncomputable def qubitUnitary (x : Fin 2 → ℂ) (hx : ∑ i, ‖x i‖ ^ 2 = 1) :
    Matrix.unitaryGroup (Fin 2) ℂ := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := ![![x 0,-star (x 1)],![x 1,star (x 0)]]
  have hh := congrArg Complex.ofReal hx
  simp only [Fin.sum_univ_two,Complex.ofReal_add,Complex.sq_norm,Complex.normSq_eq_conj_mul_self,
    Complex.ofReal_one] at hh
  refine ⟨A, Matrix.mem_unitaryGroup_iff'.mpr ?_⟩
  apply Matrix.ext
  intro i j
  rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.conjTranspose_apply]
  fin_cases i <;> fin_cases j <;>
    simp [A] <;>
    first | exact hh | (solve | ring) | simpa [add_comm, mul_comm] using hh

theorem qubitUnitary_basis (x : Fin 2 → ℂ) (hx : ∑ i, ‖x i‖ ^ 2 = 1) :
    (qubitUnitary x hx).val *ᵥ ![1,0] = x := by
  funext i
  fin_cases i <;> simp [qubitUnitary,Matrix.mulVec,dotProduct,Fin.sum_univ_two]

/-- The Haar qubit-orbit mean is independent of the choice of unit qubit. -/
theorem haarQubit_mean_independent (x : Fin 2 → ℂ) (hx : ∑ i, ‖x i‖ ^ 2 = 1)
    (f : (Fin 2 → ℂ) → ℝ) :
    (∫ U, f (U.val *ᵥ x) ∂unitaryHaar) =
      (∫ U, f (U.val *ᵥ ![1,0]) ∂unitaryHaar) := by
  let μ := unitaryHaar (n:=Fin 2)
  letI : μ.IsMulRightInvariant := unitaryHaar_rightInvariant
  have h := integral_mul_right_eq_self (μ:=μ)
    (fun U : Matrix.unitaryGroup (Fin 2) ℂ => f (U.val *ᵥ ![1,0])) (qubitUnitary x hx)
  simp_rw [show ∀ U : Matrix.unitaryGroup (Fin 2) ℂ,
      (U * qubitUnitary x hx).val *ᵥ ![1,0] = U.val *ᵥ x from fun U => by
    change (U.val * (qubitUnitary x hx).val) *ᵥ ![1,0] = _
    rw [← Matrix.mulVec_mulVec,qubitUnitary_basis]] at h
  exact h

#print axioms qubitUnitary_basis
#print axioms haarQubit_mean_independent

noncomputable def qubitEnergy (x : Fin 2 → ℂ) : ℝ := ∑ i, ‖x i‖^2

theorem qubitEnergy_nonneg (x : Fin 2 → ℂ) : 0 ≤ qubitEnergy x :=
  Finset.sum_nonneg (fun i _ => sq_nonneg ‖x i‖)

theorem qubitEnergy_smul (x : Fin 2 → ℂ) (r : ℝ) :
    qubitEnergy ((r : ℂ) • x) = r^2 * qubitEnergy x := by
  simp only [qubitEnergy, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs, Finset.mul_sum]

theorem qubitEnergy_eq_zero (x : Fin 2 → ℂ) (h : qubitEnergy x = 0) : x = 0 := by
  funext i
  have hi := Finset.single_le_sum (f:=fun k : Fin 2 => ‖x k‖^2) (fun k _ => sq_nonneg ‖x k‖) (Finset.mem_univ i)
  change ‖x i‖^2 ≤ qubitEnergy x at hi
  rw [h] at hi
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (x i)])

theorem haarQubit_homogeneous (x : Fin 2 → ℂ) (f : (Fin 2 → ℂ) → ℝ)
    (hs : ∀ (r : ℝ) (y : Fin 2 → ℂ), f ((r : ℂ) • y) = r^2 * f y) :
    (∫ U, f (U.val *ᵥ x) ∂unitaryHaar) =
      qubitEnergy x * ∫ U, f (U.val *ᵥ ![1,0]) ∂unitaryHaar := by
  by_cases h : qubitEnergy x = 0
  · have hf : f 0 = 0 := by simpa using hs 0 (0 : Fin 2 → ℂ)
    simp [qubitEnergy_eq_zero x h,qubitEnergy,hf]
  · have hp : 0 < qubitEnergy x := lt_of_le_of_ne (qubitEnergy_nonneg x) (Ne.symm h)
    let r := Real.sqrt (qubitEnergy x)
    have hr : r^2 = qubitEnergy x := Real.sq_sqrt hp.le
    have hnr : r ≠ 0 := (Real.sqrt_pos.2 hp).ne'
    let y := ((r⁻¹ : ℝ) : ℂ) • x
    have hy : qubitEnergy y = 1 := by
      rw [qubitEnergy_smul, inv_pow, ← hr, inv_mul_cancel₀ (pow_ne_zero _ hnr)]
    have hxy : (r : ℂ) • y = x := by
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hnr, Complex.ofReal_one, one_smul]
    calc
      (∫ U, f (U.val *ᵥ x) ∂unitaryHaar) = r^2 * ∫ U, f (U.val *ᵥ y) ∂unitaryHaar := by
        conv_lhs => rw [← hxy]
        simp_rw [Matrix.mulVec_smul, hs, integral_const_mul]
      _ = qubitEnergy x * ∫ U, f (U.val *ᵥ ![1,0]) ∂unitaryHaar := by
        rw [hr, haarQubit_mean_independent y hy f]

#print axioms haarQubit_homogeneous

local instance unitarySecondCountable : SecondCountableTopology (Matrix.unitaryGroup n ℂ) := by
  letI : SecondCountableTopology (Matrix n n ℂ) := inferInstanceAs (SecondCountableTopology (n → n → ℂ))
  exact (Topology.IsInducing.subtypeVal (t := (Matrix.unitaryGroup n ℂ : Set (Matrix n n ℂ)))).secondCountableTopology

section FullBlock

variable {β : Type*} [Fintype β] [DecidableEq β]

noncomputable def qubitBlock (V : Matrix.unitaryGroup (Fin 2) ℂ) :
    Matrix.unitaryGroup (Fin 2 ⊕ β) ℂ :=
  ⟨Matrix.fromBlocks V.val 0 0 1, Matrix.mem_unitaryGroup_iff.mpr (by
    rw [Matrix.star_eq_conjTranspose, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
    simp [← Matrix.star_eq_conjTranspose, V.property.2, Matrix.fromBlocks_one])⟩

theorem qubitBlock_continuous :
    Continuous (qubitBlock (β := β)) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  have hi : Continuous (fun V : Matrix.unitaryGroup (Fin 2) ℂ => V.val) := continuous_subtype_val
  rcases i with i|i <;> rcases j with j|j
  · exact (continuous_apply j).comp ((continuous_apply i).comp hi)
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const

noncomputable def twoProjected (u : Fin 2 ⊕ β → ℂ)
    (U : Matrix.unitaryGroup (Fin 2 ⊕ β) ℂ) : Fin 2 → ℂ := fun k => (U.val *ᵥ u) (Sum.inl k)

theorem twoProjected_continuous (u : Fin 2 ⊕ β → ℂ) : Continuous (twoProjected u) := by
  apply continuous_pi
  intro i
  have hU : Continuous (fun U : Matrix.unitaryGroup (Fin 2 ⊕ β) ℂ => U.val) := continuous_subtype_val
  have hentry (k : Fin 2 ⊕ β) :
      Continuous (fun U : Matrix.unitaryGroup (Fin 2 ⊕ β) ℂ => U.val (Sum.inl i) k) :=
    (continuous_apply k).comp ((continuous_apply (Sum.inl i)).comp hU)
  change Continuous (fun U : Matrix.unitaryGroup (Fin 2 ⊕ β) ℂ =>
    ∑ k, U.val (Sum.inl i) k * u k)
  exact continuous_finsetSum _ (fun k _ => (hentry k).mul continuous_const)

theorem twoProjected_qubitBlock (u : Fin 2 ⊕ β → ℂ)
    (U : Matrix.unitaryGroup (Fin 2 ⊕ β) ℂ) (V : Matrix.unitaryGroup (Fin 2) ℂ) :
    twoProjected u (qubitBlock V * U) = V.val *ᵥ twoProjected u U := by
  ext i
  change ((Matrix.fromBlocks V.val 0 0 1 * U.val) *ᵥ u) (Sum.inl i) =
    (V.val *ᵥ (fun k => (U.val *ᵥ u) (Sum.inl k))) i
  rw [← Matrix.mulVec_mulVec, Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_inl, Matrix.zero_mulVec, add_zero]
  rfl

/-- Exact first moment of every continuous homogeneous qubit test on the
    actual two-coordinate projection of a Haar-rotated input.
    The reference direction is the pushforward of Haar on U(2). -/
theorem haarFull_twoProjected_mean (u : Fin 2 ⊕ β → ℂ) (f : (Fin 2 → ℂ) → ℝ)
    (hf : Continuous f) (hs : ∀ (r : ℝ) (y : Fin 2 → ℂ), f ((r : ℂ) • y) = r^2 * f y) :
    (∫ U, f (twoProjected u U) ∂unitaryHaar) =
      (2 * (∑ k, ‖u k‖^2) / (Fintype.card (Fin 2 ⊕ β) : ℝ)) *
        ∫ V, f (V.val *ᵥ ![1,0]) ∂unitaryHaar := by
  let μ := unitaryHaar (n:=Fin 2 ⊕ β)
  let ν := unitaryHaar (n:=Fin 2)
  letI : IsProbabilityMeasure μ := unitaryHaar_probability
  letI : IsProbabilityMeasure ν := unitaryHaar_probability
  letI : μ.IsHaarMeasure := unitaryHaar_isHaar
  let g (U : Matrix.unitaryGroup (Fin 2 ⊕ β) ℂ) (V : Matrix.unitaryGroup (Fin 2) ℂ) :=
    f (twoProjected u (qubitBlock V * U))
  have hg : Continuous (Function.uncurry g) := by
    exact hf.comp ((twoProjected_continuous u).comp ((qubitBlock_continuous.comp continuous_snd).mul continuous_fst))
  have hgi : Integrable (Function.uncurry g) (μ.prod ν) := by
    apply hg.integrable_of_hasCompactSupport
    exact HasCompactSupport.of_compactSpace (Function.uncurry g)
  let c : ℝ := ∫ V, f (V.val *ᵥ ![1,0]) ∂ν
  have he (U) : (∫ V, g U V ∂ν) = qubitEnergy (twoProjected u U) * c := by
    simp_rw [g,twoProjected_qubitBlock]
    exact haarQubit_homogeneous (twoProjected u U) f hs
  have hswap := integral_integral_swap hgi
  simp_rw [he] at hswap
  have hleft (V : Matrix.unitaryGroup (Fin 2) ℂ) :
      (∫ U, g U V ∂μ) = ∫ U, f (twoProjected u U) ∂μ :=
    integral_mul_left_eq_self (fun U => f (twoProjected u U)) (qubitBlock V)
  simp_rw [hleft] at hswap
  simp only [integral_const,probReal_univ,one_smul] at hswap
  have hE : (∫ U, qubitEnergy (twoProjected u U) ∂μ) =
      2 * (∑ k, ‖u k‖^2) / (Fintype.card (Fin 2 ⊕ β) : ℝ) := by
    simp only [qubitEnergy,Fin.sum_univ_two]
    rw [integral_add]
    · change (∫ U : Matrix.unitaryGroup (Fin 2 ⊕ β) ℂ, ‖(U.val *ᵥ u) (Sum.inl 0)‖^2 ∂unitaryHaar) +
          (∫ U : Matrix.unitaryGroup (Fin 2 ⊕ β) ℂ, ‖(U.val *ᵥ u) (Sum.inl 1)‖^2 ∂unitaryHaar) = _
      rw [unitaryHaar_coordinate_energy u (Sum.inl 0),unitaryHaar_coordinate_energy u (Sum.inl 1)]
      ring
    · have hcont : Continuous (fun U : Matrix.unitaryGroup (Fin 2 ⊕ β) ℂ =>
          ‖(twoProjected u U) 0‖^2) := ((continuous_apply 0).comp (twoProjected_continuous u)).norm.pow 2
      exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · have hcont : Continuous (fun U : Matrix.unitaryGroup (Fin 2 ⊕ β) ℂ =>
          ‖(twoProjected u U) 1‖^2) := ((continuous_apply 1).comp (twoProjected_continuous u)).norm.pow 2
      exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_mul_const,hE] at hswap
  exact hswap.symm

#print axioms haarFull_twoProjected_mean
end FullBlock

section ActualMoment

open Filter
open scoped Topology

variable {R : Type} [Fintype R] {S : R → Vec → Prop} {L : ℝ}

/-- The manuscript's weighted Bloch spin tests are continuous, including
    the zero vector where bare spin itself need not be continuous. -/
theorem regular_moment_continuous (F : Tests S) (hr : F.Regular L) (i : R) :
    Continuous (moment (F.f i)) := by
  apply continuous_iff_continuousAt.2
  intro u
  have he : Continuous fun v : Fin 2 → ℂ => energy v := by
    unfold energy
    exact continuous_finsetSum _ (fun k _ => (continuous_apply k).norm.pow 2)
  have hg : Continuous fun v : Fin 2 → ℂ => gap v u := by
    unfold gap
    exact continuous_finsetSum _ (fun k _ => ((continuous_apply k).sub continuous_const).norm.pow 2)
  let B (v : Fin 2 → ℂ) := L * (energy v + energy u) * gap v u
  have hb : Continuous B := (continuous_const.mul (he.add continuous_const)).mul hg
  have hb0 : B u = 0 := by simp [B,gap]
  have hbt : Tendsto (fun v => Real.sqrt (B v)) (𝓝 u) (𝓝 0) := by
    have ht := (Real.continuous_sqrt.comp hb).continuousAt (x:=u)
    change Tendsto (fun v => Real.sqrt (B v)) (𝓝 u) (𝓝 (Real.sqrt (B u))) at ht
    rwa [hb0,Real.sqrt_zero] at ht
  change Tendsto (moment (F.f i)) (𝓝 u) (𝓝 (moment (F.f i) u))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun v => by
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (F.moment_bound hr i v u)) hbt

/-- The exact full Haar mean for the actual weighted Bloch test used by the
    existing regular-test score, with true two-column Haar sampling. -/
theorem haarFull_actual_moment {β : Type*} [Fintype β] [DecidableEq β]
    (u : Fin 2 ⊕ β → ℂ) (F : Tests S) (hr : F.Regular L) (i : R) :
    (∫ U, moment (F.f i) (twoProjected u U) ∂unitaryHaar) =
      ((∑ k, ‖u k‖^2) / (Fintype.card (Fin 2 ⊕ β) : ℝ)) *
        ∫ V, F.f i (spin (V.val *ᵥ ![1,0])) ∂unitaryHaar := by
  rw [haarFull_twoProjected_mean u (moment (F.f i)) (regular_moment_continuous F hr i)]
  · have hv (V : Matrix.unitaryGroup (Fin 2) ℂ) : energy (V.val *ᵥ ![1,0]) = 1 := by
      unfold energy
      rw [unitary_energy]
      simp [Fin.sum_univ_two]
    simp_rw [moment, hv]
    simp only [Nat.cast_ofNat, integral_const_mul]
    ring
  · intro r y
    exact moment_scale (F.f i) r y

#print axioms regular_moment_continuous
#print axioms haarFull_actual_moment
end ActualMoment

section ReferenceSphere

open Filter
open scoped Topology

variable {R : Type} [Fintype R] {S : R → Vec → Prop} {L δ : ℝ}

theorem qubitUnitary_act (x : Ray 2) (v : Fin 2 → ℂ) :
    (qubitUnitary x.val x.property).val *ᵥ v = Rotation.act v x.val := by
  funext i
  fin_cases i <;> simp [qubitUnitary,Matrix.mulVec,dotProduct,Fin.sum_univ_two,Rotation.act] <;> ring

noncomputable def haarSphereMean (F : Tests S) (i : R) : ℝ :=
  ∫ V : Matrix.unitaryGroup (Fin 2) ℂ, F.f i (spin (V.val *ᵥ ![1,0])) ∂unitaryHaar

/-- On the actual regular tests, the finite packing mean is within its
    usual mesh error of the genuine Haar sphere pushforward mean. -/
theorem packingMean_near_haarSphereMean (F : Tests S) (hr : F.Regular L)
    (P : Packing Rotation.D δ) (hδ : 0 < δ) {η : ℝ} (hη : 0 ≤ η)
    (hb : 4*L*δ ≤ η^2) (i : R) :
    |haarSphereMean F i - Rotation.average F P i| ≤ η := by
  let μ := unitaryHaar (n:=Fin 2)
  letI : IsProbabilityMeasure μ := unitaryHaar_probability
  letI : μ.IsHaarMeasure := unitaryHaar_isHaar
  let _ : Nonempty P.points := P.nonempty.to_subtype
  let Q := Distribution.uniform P.points
  let T (V : Matrix.unitaryGroup (Fin 2) ℂ) := V.val *ᵥ ![1,0]
  have hT (V) : energy (T V) = 1 := by
    unfold T energy
    rw [unitary_energy]
    simp [Fin.sum_univ_two]
  have hcont : Continuous T := by
    apply continuous_pi
    intro i
    have hU : Continuous (fun V : Matrix.unitaryGroup (Fin 2) ℂ => V.val) := continuous_subtype_val
    have hc (k : Fin 2) : Continuous (fun V : Matrix.unitaryGroup (Fin 2) ℂ => V.val i k) :=
      (continuous_apply k).comp ((continuous_apply i).comp hU)
    change Continuous (fun V : Matrix.unitaryGroup (Fin 2) ℂ => ∑ k, V.val i k * (![1,0] : Fin 2 → ℂ) k)
    exact continuous_finsetSum _ (fun k _ => (hc k).mul continuous_const)
  let g (x : P.points) (V : Matrix.unitaryGroup (Fin 2) ℂ) :=
    moment (F.f i) (Rotation.act (T V) x.val.val)
  have hg (x : P.points) : Integrable (g x) μ := by
    have hc : Continuous (g x) := by
      apply (regular_moment_continuous F hr i).comp
      apply continuous_pi
      intro j
      have hc₀ := (continuous_apply (0 : Fin 2)).comp hcont
      have hc₁ := (continuous_apply (1 : Fin 2)).comp hcont
      fin_cases j
      · exact (hc₀.mul continuous_const).sub (hc₁.mul continuous_const)
      · exact (hc₀.mul continuous_const).add (hc₁.mul continuous_const)
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hall (x : P.points) : (∫ V, g x V ∂μ) = haarSphereMean F i / 2 := by
    have hx (V : Matrix.unitaryGroup (Fin 2) ℂ) :
        g x V = moment (F.f i) (T (qubitUnitary x.val.val x.val.property * V)) := by
      change moment (F.f i) (Rotation.act (T V) x.val.val) =
        moment (F.f i) (((qubitUnitary x.val.val x.val.property).val * V.val) *ᵥ ![1,0])
      rw [← Matrix.mulVec_mulVec,qubitUnitary_act]
    simp_rw [hx]
    rw [integral_mul_left_eq_self (fun V => moment (F.f i) (T V))]
    simp_rw [moment,hT,Nat.cast_ofNat]
    rw [integral_const_mul]
    unfold haarSphereMean
    change (1 / 2 : ℝ) * _ = _
    ring
  let G (V : Matrix.unitaryGroup (Fin 2) ℂ) := Q.mean (fun x => g x V)
  have hG : Integrable G μ := by
    change Integrable (fun V => ∑ x, Q.p x * g x V) μ
    exact integrable_finsetSum _ (fun x _ => (hg x).const_mul _)
  have hMG : (∫ V, G V ∂μ) = haarSphereMean F i / 2 := by
    change (∫ V, ∑ x, Q.p x * g x V ∂μ) = _
    rw [integral_finsetSum _ (fun x _ => (hg x).const_mul _)]
    simp_rw [integral_const_mul,hall,← Finset.sum_mul,Q.total,one_mul]
  let avg := Rotation.average F P i / 2
  have hbound (V) : ‖G V - avg‖ ≤ η/2 := by
    have h := Rotation.averaged_moment F P hr hδ hη hb (T V) i
    have h' : |G V - Rotation.average F P i * (energy (T V)/2)| ≤ η * (energy (T V)/2) := h
    rw [hT] at h'
    rw [Real.norm_eq_abs]
    convert h' using 1 <;> (try dsimp [avg]) <;> ring
  have h := norm_integral_le_of_norm_le_const (μ:=μ) (Filter.Eventually.of_forall hbound)
  rw [integral_sub hG (integrable_const avg),hMG] at h
  simp only [integral_const,probReal_univ,one_smul,Real.norm_eq_abs,mul_one] at h
  exact abs_le.mpr (by have hh := abs_le.mp h; dsimp [avg] at hh; constructor <;> linarith [hh.1,hh.2])

/-- This identifies the reference limit used in the project with the
    actual Haar rotationally invariant Bloch-sphere reference. -/
theorem packingLimit_eq_haarSphereMean (F : Tests S) (hr : F.Regular L)
    (w : R → ℝ) (hw : Rotation.Limit F w) (i : R) :
    w i = haarSphereMean F i := by
  by_contra h
  let ε := |w i - haarSphereMean F i|
  have hε : 0 < ε := abs_pos.2 (sub_ne_zero.2 h)
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one hr.1
  let a := min (ε/4) (ε^2/(64*L))
  have ha : 0 < a := lt_min (by positivity) (by positivity)
  obtain ⟨δ,hδ,hδa,P,hP⟩ := hw a ha
  have hδ' : 4*L*δ ≤ (ε/4)^2 := by
    have hx := hδa.le.trans (min_le_right (ε/4) (ε^2/(64*L)))
    have hx' := (le_div_iff₀ (by positivity : 0 < 64*L)).1 hx
    nlinarith
  have hh := packingMean_near_haarSphereMean F hr P hδ (show 0 ≤ ε/4 by positivity) hδ' i
  have hae : a ≤ ε/4 := min_le_left _ _
  have hp := (hP i).trans_le hae
  have ht : ε ≤ |Rotation.average F P i - w i| + |haarSphereMean F i - Rotation.average F P i| := by
    change |w i - haarSphereMean F i| ≤ _
    rw [abs_sub_comm (w i) (haarSphereMean F i)]
    have he := abs_add_le (haarSphereMean F i - Rotation.average F P i) (Rotation.average F P i - w i)
    rw [show haarSphereMean F i - Rotation.average F P i + (Rotation.average F P i - w i) =
      haarSphereMean F i - w i by ring] at he
    linarith
  linarith

#print axioms packingMean_near_haarSphereMean
#print axioms packingLimit_eq_haarSphereMean
end ReferenceSphere

section UnitaryAction

open Module
open scoped InnerProductSpace

variable {n : Type*} [Fintype n] [DecidableEq n]

noncomputable def unitaryEuclideanIso (U : Matrix.unitaryGroup n ℂ) :
    EuclideanSpace ℂ n ≃ₗᵢ[ℂ] EuclideanSpace ℂ n where
  toLinearEquiv := (WithLp.linearEquiv 2 ℂ (n → ℂ)).trans
    ((Matrix.UnitaryGroup.toLinearEquiv U).trans (WithLp.linearEquiv 2 ℂ (n → ℂ)).symm)
  norm_map' x := by
    apply le_antisymm
    · apply le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      exact (unitary_energy U x.ofLp).le
    · apply le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      exact (unitary_energy U x.ofLp).ge

@[simp] theorem unitaryEuclideanIso_apply (U : Matrix.unitaryGroup n ℂ)
    (x : EuclideanSpace ℂ n) : unitaryEuclideanIso U x = WithLp.toLp 2 (U.val *ᵥ x.ofLp) := rfl

theorem unitaryEuclideanIso_mul (U V : Matrix.unitaryGroup n ℂ) (x : EuclideanSpace ℂ n) :
    unitaryEuclideanIso (U*V) x = unitaryEuclideanIso U (unitaryEuclideanIso V x) := by
  simp only [unitaryEuclideanIso_apply,WithLp.ofLp_toLp]
  change WithLp.toLp 2 ((U.val*V.val) *ᵥ x.ofLp) = _
  rw [← Matrix.mulVec_mulVec]

theorem unitaryEuclideanIso_one (x : EuclideanSpace ℂ n) :
    unitaryEuclideanIso (1 : Matrix.unitaryGroup n ℂ) x=x := by
  rw [unitaryEuclideanIso_apply]
  change WithLp.toLp 2 ((1 : Matrix n n ℂ) *ᵥ x.ofLp) = _
  simp

theorem unitaryEuclideanIso_jointContinuous :
    Continuous fun p : Matrix.unitaryGroup n ℂ × EuclideanSpace ℂ n => unitaryEuclideanIso p.1 p.2 := by
  simp only [unitaryEuclideanIso_apply]
  apply (PiLp.continuous_toLp 2 (fun _ : n => ℂ)).comp
  apply continuous_pi
  intro j
  have hU : Continuous (fun U : Matrix.unitaryGroup n ℂ => U.val) := continuous_subtype_val
  have hA (k : n) : Continuous (fun p : Matrix.unitaryGroup n ℂ × EuclideanSpace ℂ n => p.1.val j k) :=
    ((continuous_apply k).comp ((continuous_apply j).comp hU)).comp continuous_fst
  have hX (k : n) : Continuous (fun p : Matrix.unitaryGroup n ℂ × EuclideanSpace ℂ n => p.2.ofLp k) :=
    ((continuous_apply k).comp (PiLp.continuous_ofLp 2 (fun _ : n => ℂ))).comp continuous_snd
  change Continuous (fun p : Matrix.unitaryGroup n ℂ × EuclideanSpace ℂ n => ∑ k, p.1.val j k * p.2.ofLp k)
  exact continuous_finsetSum _ (fun k _ => (hA k).mul (hX k))

#print axioms unitaryEuclideanIso_mul
#print axioms unitaryEuclideanIso_jointContinuous

end UnitaryAction


section Frames
open scoped InnerProductSpace
open Module
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem unitary_twoFrame_transitive (j : Fin 2 ↪ n)
    (v : Fin 2 → EuclideanSpace ℂ n) (hv : Orthonormal ℂ v) :
    ∃ U : Matrix.unitaryGroup n ℂ, ∀ i,
      unitaryEuclideanIso U (EuclideanSpace.basisFun n ℂ (j i)) = v i := by
  classical
  let e : Fin 2 ≃ Set.range j := Equiv.ofInjective j j.injective
  let w (k : n) := if hk : k ∈ Set.range j then v (e.symm ⟨k,hk⟩) else 0
  have hw : Orthonormal ℂ ((Set.range j).domRestrict w) := by
    convert hv.comp e.symm e.symm.injective using 1
    funext k
    exact dif_pos k.property
  have hdim : finrank ℂ (EuclideanSpace ℂ n) = Fintype.card n := by simp
  obtain ⟨b,hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hdim hw
  let a := EuclideanSpace.basisFun n ℂ
  let U : Matrix.unitaryGroup n ℂ := ⟨a.toBasis.toMatrix b, a.toMatrix_orthonormalBasis_mem_unitary b⟩
  refine ⟨U,fun i => ?_⟩
  rw [unitaryEuclideanIso_apply, EuclideanSpace.basisFun_apply]
  have hbi : b (j i) = v i := by
    have hi : j i ∈ Set.range j := ⟨i,rfl⟩
    have hh : e i = ⟨j i,hi⟩ := rfl
    rw [hb (j i) hi]
    change (if hk : j i ∈ Set.range j then v (e.symm ⟨j i,hk⟩) else 0) = v i
    rw [dif_pos hi, ← hh, Equiv.symm_apply_apply]
  ext k
  change ((a.toBasis.toMatrix b) *ᵥ (EuclideanSpace.single (j i) (1:ℂ)).ofLp) k = (v i).ofLp k
  simp [Matrix.mulVec, dotProduct, a, Module.Basis.toMatrix_apply, ← hbi, EuclideanSpace.basisFun_repr]

#print axioms unitary_twoFrame_transitive
end Frames

end SingleCopyGisin.Svetlichny.PrivateHaar







