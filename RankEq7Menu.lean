module

public import RankEq7Hidden

@[expose] public section

namespace SingleCopyGisin
open HighRank
open scoped BigOperators

noncomputable def overlapRatio {k : ℕ} (p : Fin k → ℝ)
    (U V : ProjectiveOutcome k) : ℝ :=
  ‖ambientDiagInner p V.ray U.ray‖^2 / schmidtMass p U.ray

abbrev OverlapTest (k : ℕ) := ProjectiveOutcome k × ProjectiveOutcome k

noncomputable def chainTests {k : ℕ} (N : ℕ) (R : ℕ → ProjectiveOutcome k) :
    Finset (OverlapTest k) := by
  classical
  exact (Finset.range N).biUnion fun j =>
    (Finset.univ.erase (R (j+1)).2).image fun v => (R j, ((R (j+1)).1,v))

theorem mem_chainTests {k N : ℕ} (R : ℕ → ProjectiveOutcome k) (j : ℕ) (hj : j < N)
    (v : Fin k) (hv : v ≠ (R (j+1)).2) : (R j, ((R (j+1)).1,v)) ∈ chainTests N R := by
  classical
  exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_range.mpr hj,
    Finset.mem_image.mpr ⟨v,Finset.mem_erase.mpr ⟨hv,Finset.mem_univ _⟩,rfl⟩⟩

theorem eq7_finite_chain_tests {k : ℕ} (p : Fin k → ℝ) (a b : Fin k) (hab : a ≠ b)
    (hq : 0 < p b) (hp : p b ≤ p a) (ε : ℝ) (hε : 0 < ε) :
    ∃ T : Finset (OverlapTest k),
      ∀ {L : Type} [Fintype L] (w : L → ℝ) (hW : ∀ l, 0 ≤ w l)
        (A : L → Basis k → Fin k),
        (∀ t ∈ T, wm w (fun l => A l t.1.1 = t.1.2 ∧ A l t.2.1 = t.2.2) ≤ overlapRatio p t.1 t.2) →
        wm w (fun l => A l (computationalBasis k) = b) ≤ ε := by
  obtain ⟨N,R,hN,hR₀,hRN,hm,hcost⟩ := eq7_physical_chain p a b hab hq hp ε hε
  refine ⟨chainTests N R,fun w hw A hT => ?_⟩
  have hSame : (R N).1 = (R 0).1 := by rw [hRN,hR₀]; rfl
  have hDiff : (R 0).2 ≠ (R N).2 := by simpa [hR₀,hRN,schmidtEndpoint] using hab.symm
  have hB := eq7_hidden_bound_actual_cost w hw A (fun j => (R j).1) R p id N hSame hDiff
    (fun _ => rfl) (fun j hj v hv => hT _ (mem_chainTests R j hj v hv))
  exact (by simpa only [hR₀] using! hB.trans hcost.le)

theorem eq7_finite_tests_all_nonleading {k : ℕ} (p : Fin k → ℝ) (a : Fin k) (ε : ℝ)
    (hε : 0 < ε) (hle : ∀ j, p j ≤ p a) (h₀ : ∀ j, 0 ≤ p j) :
    ∃ T : Finset (OverlapTest k),
      ∀ {L : Type} [Fintype L] (w : L → ℝ) (hW : ∀ l, 0 ≤ w l)
        (A : L → Basis k → Fin k),
        (∀ t ∈ T, wm w (fun l => A l t.1.1 = t.1.2 ∧ A l t.2.1 = t.2.2) ≤ overlapRatio p t.1 t.2) →
        (∀ j, p j = 0 → wm w (fun l => A l (computationalBasis k) = j) ≤ 0) →
        wm w (fun l => A l (computationalBasis k) ≠ a) ≤ ε := by
  classical
  let δ : ℝ := ε / ((k : ℝ)+1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let good := fun j => j ≠ a ∧ 0 < p j
  have P (j : Fin k) : ∃ T : Finset (OverlapTest k),
      ∀ {L : Type} [Fintype L] (w : L → ℝ) (hW : ∀ l, 0 ≤ w l)
        (A : L → Basis k → Fin k),
        (∀ t ∈ T, wm w (fun l => A l t.1.1 = t.1.2 ∧ A l t.2.1 = t.2.2) ≤ overlapRatio p t.1 t.2) →
        good j → wm w (fun l => A l (computationalBasis k) = j) ≤ δ := by
    by_cases hj : good j
    · obtain ⟨T,hT⟩ := eq7_finite_chain_tests p a j hj.1.symm hj.2 (hle j) δ hδ
      exact ⟨T,fun w hw A hT' _ => hT w hw A hT'⟩
    · exact ⟨∅,fun _ _ _ _ hp => (hj hp).elim⟩
  choose T hT using P
  let S := Finset.univ.biUnion T
  refine ⟨S,fun w hw A hS hz => ?_⟩
  have hn (j : Fin k) (hj : j ≠ a) :
      wm w (fun l => A l (computationalBasis k) = j) ≤ δ := by
    by_cases H : 0 < p j
    · exact hT j w hw A
        (fun t ht => hS t (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,ht⟩)) ⟨hj,H⟩
    · exact (hz j (le_antisymm (le_of_not_gt H) (h₀ j))).trans hδ.le
  rw [weight_missing_eq_sum w A (computationalBasis k) a]
  calc
    _ ≤ ∑ j ∈ Finset.univ.erase a, δ := Finset.sum_le_sum fun j hj => hn j (Finset.ne_of_mem_erase hj)
    _ ≤ ε := by
      rw [Finset.sum_const,nsmul_eq_mul]
      have hk : ((Finset.univ.erase a).card : ℝ) ≤ (k : ℝ)+1 := by
        have hu : (Finset.univ.erase a).card ≤ k :=
          (Finset.card_le_card (Finset.erase_subset a Finset.univ)).trans (by simp)
        exact (by exact_mod_cast hu : ((Finset.univ.erase a).card : ℝ) ≤ k).trans (by linarith)
      dsimp [δ]
      rw [← mul_div_assoc,mul_comm (((Finset.univ.erase a).card : ℝ)) ε,mul_div_assoc]
      exact mul_le_of_le_one_right hε.le ((div_le_one (by positivity)).mpr hk)

end SingleCopyGisin
#print axioms SingleCopyGisin.eq7_finite_tests_all_nonleading
