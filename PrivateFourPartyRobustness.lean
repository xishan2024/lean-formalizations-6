module

public import PrivateFourPartyAnchors
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

namespace SingleCopyGisin.Svetlichny.PrivateFourParty
open scoped BigOperators Topology Matrix
open Filter
noncomputable section

/-- A fixed four-by-four invertible matrix has a uniform inverse row
bound in a neighborhood; the radius is measured in matrix coordinates. -/
theorem moment_matrix_neighborhood (A : Matrix (Fin 4) (Fin 4) ℝ)
    (hA : IsUnit A.det) :
    ∃ ε K : ℝ, 0 < ε ∧ 0 ≤ K ∧ ∀ B : Matrix (Fin 4) (Fin 4) ℝ,
      (∀ i j, |B i j - A i j| < ε) →
      IsUnit B.det ∧ ∀ i, ∑ j, |B⁻¹ i j| ≤ K := by
  have hcont : ContinuousAt (fun B : Matrix (Fin 4) (Fin 4) ℝ => B⁻¹) A := by
    apply continuousAt_matrix_inv
    rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hA.ne_zero
  let K := 1 + ∑ i : Fin 4, ∑ j : Fin 4, |A⁻¹ i j|
  have hK : 0 ≤ K := by
    dsimp [K]
    positivity
  have hdet : ∀ᶠ B : Matrix (Fin 4) (Fin 4) ℝ in 𝓝 A, IsUnit B.det := by
    have hn : ∀ᶠ B : Matrix (Fin 4) (Fin 4) ℝ in 𝓝 A, B.det ≠ 0 :=
      continuous_id.matrix_det.continuousAt.eventually
        (IsOpen.mem_nhds isClosed_singleton.isOpen_compl (show A.det ∈ ({0} : Set ℝ)ᶜ from hA.ne_zero))
    exact hn.mono fun _ h => isUnit_iff_ne_zero.mpr h
  have hInv : ∀ᶠ B : Matrix (Fin 4) (Fin 4) ℝ in 𝓝 A, ∀ i, ∑ j, |B⁻¹ i j| ≤ K := by
    rw [eventually_all]
    intro i
    have hK' : ∑ j, |A⁻¹ i j| < K := by
      have he := Finset.single_le_sum
        (f := fun i : Fin 4 => ∑ j : Fin 4, |A⁻¹ i j|)
        (fun k _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
      dsimp [K]
      linarith
    have hrow : Continuous (fun B : Matrix (Fin 4) (Fin 4) ℝ => ∑ j : Fin 4, |B i j|) := by
      apply continuous_finsetSum
      intro j _
      exact (((continuous_apply j).comp (continuous_apply i)) : Continuous (fun B : Matrix (Fin 4) (Fin 4) ℝ => B i j)).abs
    exact ((hrow.continuousAt.comp hcont).eventually (Iio_mem_nhds hK')).mono
      (fun _ h => h.le)
  have hn : {B : Matrix (Fin 4) (Fin 4) ℝ | IsUnit B.det ∧ ∀ i, ∑ j, |B⁻¹ i j| ≤ K} ∈ 𝓝 A :=
    hdet.and hInv
  let S : Set (Fin 4 → Fin 4 → ℝ) := {B | IsUnit (show Matrix (Fin 4) (Fin 4) ℝ from B).det ∧
    ∀ i, ∑ j, |(show Matrix (Fin 4) (Fin 4) ℝ from B)⁻¹ i j| ≤ K}
  let Af : Fin 4 → Fin 4 → ℝ := fun i j => A i j
  have hn' : S ∈ 𝓝 Af := hn
  obtain ⟨ε,hε,hclose⟩ := Metric.mem_nhds_iff.mp hn'
  refine ⟨ε,K,hε,hK,?_⟩
  intro B hB
  let Bf : Fin 4 → Fin 4 → ℝ := fun i j => B i j
  have hc : Bf ∈ Metric.ball Af ε := by
    apply Metric.mem_ball.mpr
    apply (dist_pi_lt_iff hε).mpr
    intro i
    apply (dist_pi_lt_iff hε).mpr
    intro j
    exact hB i j
  exact hclose hc

variable {B : Type} [Fintype B]

/-- The normalized columns of the measured bump moments are close to the
chosen anchors whenever the four supports are sufficiently small. -/
theorem normalized_column_close (v : B → Vec) (bump : Fin 4 → B → ℝ)
    (z : Fin 4 → Sphere) (ε : ℝ) (hε : 0 < ε)
    (hb : ∀ k b, 0 ≤ bump k b)
    (hm : ∀ k, 0 < ∑ b, bump k b)
    (hs : ∀ k b, bump k b ≠ 0 →
      ∀ i, |v b i-(z k).val i| ≤ ε/2) :
    ∀ i k,
      |overlapMomentMatrix v bump i k / (∑ b, bump k b) - anchorMatrix z i k| < ε := by
  intro i k
  have he (j : Fin 4) (b : B) (hb' : bump k b ≠ 0) :
      |liftedBloch (v b) j - liftedBloch (z k).val j| ≤ ε/2 := by
    refine Fin.cases ?_ (fun l => ?_) j
    · simp [liftedBloch]
      positivity
    · exact hs k b hb' l
  let m := ∑ b, bump k b
  have hm' : 0 < m := hm k
  change |(∑ b, bump k b * liftedBloch (v b) i) / m - liftedBloch (z k).val i| < ε
  have hz :
      ((∑ b, bump k b * liftedBloch (v b) i) / m - liftedBloch (z k).val i) =
      (∑ b, bump k b * (liftedBloch (v b) i - liftedBloch (z k).val i))/m := by
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
    change _ = ((∑ b, bump k b * liftedBloch (v b) i) - m * liftedBloch (z k).val i)/m
    field_simp
  rw [hz,abs_div,abs_of_pos hm']
  have hsum : |∑ b, bump k b * (liftedBloch (v b) i - liftedBloch (z k).val i)| ≤ m*(ε/2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ b, bump k b * (ε/2) := by
        apply Finset.sum_le_sum
        intro b _
        by_cases hy : bump k b = 0
        · simp [hy]
        · rw [abs_mul,abs_of_nonneg (hb k b)]
          exact mul_le_mul_of_nonneg_left (he i b hy) (hb k b)
      _ = m * (ε/2) := (Finset.sum_mul _ _ _).symm
  apply (div_lt_iff₀ hm').2
  nlinarith [mul_pos hm' hε]

end
end SingleCopyGisin.Svetlichny.PrivateFourParty
