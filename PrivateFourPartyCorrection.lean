module

public import PrivateFourPartyNetwork

@[expose] public section

namespace SingleCopyGisin.Svetlichny.PrivateFourParty
open scoped BigOperators Matrix Topology
open Filter
noncomputable section
variable {I B : Type} [Fintype I] [Fintype B]

/-- Uniformly small node discrepancies have uniformly small edge flows
on a fixed finite overlap network. The tolerance does not depend on the
outcome count, the moment matrices, or the measurement setting. -/
theorem small_overlap_network_drift (E : I → I → Prop) (root : I)
    (hs : ∀ i j, E i j → E j i) (hc : ∀ i, Relation.ReflTransGen E root i)
    (η : ℝ) (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : I → Fin 4 → ℝ,
      (∀ k, ∑ i, δ i k = 0) →
      (∀ i k, |δ i k| < ε) →
      ∃ F : I → I → Fin 4 → ℝ,
        (∀ i j k, F i j k = -F j i k) ∧
        (∀ i j, ¬E i j → ∀ k, F i j k = 0) ∧
        (∀ j k, ∑ i, F i j k = δ j k) ∧
        ∀ i j k, |F i j k| ≤ η := by
  classical
  choose P hanti hsupport hcol using fun i => Redistribution.path hs (hc i)
  let F := fun (δ : I → Fin 4 → ℝ) i j k => ∑ u, δ u k * P u i j
  have hnb : ∀ᶠ δ : I → Fin 4 → ℝ in 𝓝 0, ∀ i j k, |F δ i j k| ≤ η := by
    simp_rw [eventually_all]
    intro i j k
    have hcont : Continuous (fun δ : I → Fin 4 → ℝ => |F δ i j k|) := by
      apply Continuous.abs
      unfold F
      apply continuous_finsetSum
      intro s _
      fun_prop
    have h0 : |F 0 i j k| < η := by simpa [F] using hη
    exact (hcont.continuousAt.eventually (Iio_mem_nhds h0)).mono fun _ h => h.le
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hnb
  refine ⟨ε,hε,?_⟩
  intro δ ht hδ
  have hd : δ ∈ Metric.ball (0 : I → Fin 4 → ℝ) ε := by
    rw [Metric.mem_ball,dist_pi_lt_iff hε]
    intro i
    rw [dist_pi_lt_iff hε]
    intro k
    simpa [Real.dist_eq] using hδ i k
  refine ⟨F δ,?_,?_,?_,he hd⟩
  · intro i j k
    dsimp [F]
    conv_lhs => arg 2; ext u; rw [hanti u i j,mul_neg]
    rw [Finset.sum_neg_distrib]
  · intro i j h k
    simp [F,hsupport _ i j h]
  · intro j k
    dsimp [F]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,hcol,mul_sub,Finset.sum_sub_distrib,mul_ite,mul_one,mul_zero]
    by_cases hj : j = root <;> simp [eq_comm,hj,ht k]

/-- A single tolerance (independent of the experimental outcome count)
suffices to replace approximate cap moments by the exact common target,
once the finite cap network gives uniformly conditioned overlap matrices
and keeps the associated bumps in reserve. -/
theorem uniform_cap_moment_correction (E : I → I → Prop) (root : I)
    (hs : ∀ i j, E i j → E j i) (hc : ∀ i, Relation.ReflTransGen E root i)
    (K : ℝ) (hK : 0 ≤ K) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (B : Type) [Fintype B] (v : B → Vec) (p : I → B → ℝ)
      (bump : I → I → Fin 4 → B → ℝ) (μ : I → Fin 4 → ℝ),
      (∀ i j, bump i j = bump j i) →
      (∀ i j k b, 0 ≤ bump i j k b) →
      (∀ i b, ∑ j, ∑ k, bump i j k b ≤ p i b) →
      (∀ i j, i ≠ j → E i j → IsUnit (overlapMomentMatrix v (bump i j)).det) →
      (∀ i j k, i ≠ j → E i j →
        ∑ l, |((overlapMomentMatrix v (bump i j))⁻¹) k l| ≤ K) →
      (∀ k, ∑ i, μ i k = ∑ i, massMoment v (p i) k) →
      (∀ i k, |μ i k - massMoment v (p i) k| < ε) →
      ∃ q : I → B → ℝ, (∀ i b, 0 ≤ q i b) ∧
        (∀ b, ∑ i, q i b = ∑ i, p i b) ∧
        (∀ i, massMoment v (q i) = μ i) ∧
        (∀ i b, p i b = 0 → q i b = 0) := by
  let η := 1 / (K+1)
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨ε,hε,hflow⟩ := small_overlap_network_drift E root hs hc η hη
  refine ⟨ε,hε,?_⟩
  intro B _ v p bump μ hsym hb hp hdet hInv htotal hclose
  let δ := fun i k => μ i k - massMoment v (p i) k
  have ht (k : Fin 4) : ∑ i, δ i k = 0 := by simp [δ,Finset.sum_sub_distrib,htotal]
  obtain ⟨F,hanti,hedge,hnet,hF⟩ := hflow δ ht hclose
  have hz (i : I) (k : Fin 4) : F i i k = 0 := by linarith [hanti i i k]
  have hact (i j : I) (h : F i j ≠ 0) : i ≠ j ∧ E i j := by
    constructor
    · rintro rfl
      exact h (funext (hz i))
    · by_contra hn
      exact h (funext (hedge i j hn))
  have hsmall (i j : I) (k : Fin 4) :
      (∑ l, |((overlapMomentMatrix v (bump i j))⁻¹) k l|) *
        (Finset.univ.sup' Finset.univ_nonempty (fun l => |F i j l|)) ≤ 1 := by
    by_cases h : F i j = 0
    · simp [h]
    obtain ⟨hne,he⟩ := hact i j h
    have hSup : Finset.univ.sup' Finset.univ_nonempty (fun l => |F i j l|) ≤ η :=
      Finset.sup'_le _ _ (fun l _ => hF i j l)
    have hInv₀ : 0 ≤ ∑ l, |((overlapMomentMatrix v (bump i j))⁻¹) k l| :=
      Finset.sum_nonneg fun l _ => abs_nonneg _
    have hSup₀ : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun l => |F i j l|) :=
      (abs_nonneg (F i j 0)).trans (Finset.le_sup' (fun l : Fin 4 => |F i j l|) (Finset.mem_univ (0 : Fin 4)))
    refine (mul_le_mul (hInv i j k hne he) hSup hSup₀ hK).trans ?_
    dsimp [η]
    rw [← mul_div_assoc,mul_one,(div_le_iff₀ (show 0 < K+1 by linarith))]
    linarith
  obtain ⟨q,hq,hmass,hM,hzero⟩ := apply_overlap_network v p bump F δ hsym hb hp hanti hnet
    (fun i j h => hdet i j (hact i j h).1 (hact i j h).2) hsmall
  refine ⟨q,hq,hmass,?_,hzero⟩
  intro i
  rw [hM]
  funext k
  change massMoment v (p i) k + (μ i k - massMoment v (p i) k) = μ i k
  ring

end
end SingleCopyGisin.Svetlichny.PrivateFourParty
