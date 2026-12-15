module

public import Mathlib.Tactic

@[expose] public section

namespace SingleCopyGisin.HighRank
open scoped BigOperators

variable {L A X : Type*} [Fintype L] [Fintype A] [DecidableEq A]

noncomputable def wm (w : L → ℝ) (E : L → Prop) : ℝ := by
  classical
  exact ∑ k, if E k then w k else 0

theorem wm_mono (w : L → ℝ) (hw : ∀ k, 0 ≤ w k) {E F : L → Prop}
    (h : ∀ k, E k → F k) : wm w E ≤ wm w F := by
  classical
  unfold wm
  exact Finset.sum_le_sum fun i _ => by by_cases hE : E i <;> by_cases hF : F i <;> simp_all [hw]

theorem wm_disj_le (w : L → ℝ) (hw : ∀ k, 0 ≤ w k) (E F : L → Prop) :
    wm w (fun k => E k ∨ F k) ≤ wm w E + wm w F := by
  classical
  unfold wm
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by by_cases hE : E i <;> by_cases hF : F i <;> simp_all [hw]

theorem zero_w_of_wm_le_zero (w : L → ℝ) (hw : ∀ k, 0 ≤ w k) (E : L → Prop)
    (h : wm w E ≤ 0) {k : L} (hk : E k) : w k = 0 := by
  classical
  have H : w k ≤ wm w E := by
    unfold wm
    calc
      w k = (if E k then w k else 0) := by simp [hk]
      _ ≤ ∑ i, if E i then w i else 0 :=
        Finset.single_le_sum (f := fun i => if E i then w i else 0) (fun i _ => by by_cases hi : E i <;> simp [hi,hw]) (Finset.mem_univ k)
  exact le_antisymm (H.trans h) (hw k)

/-- Equation (13) on the two bases chosen around the third Schmidt direction.
Only the mass missing the leading Schmidt direction remains at the target. -/
theorem singleton_weight_le_miss (w : L → ℝ) (hw : ∀ k, 0 ≤ w k)
    (a : L → X → A) (x₀ u z v : X) (b₀ bu bz bv : A)
    (projected_z : ∀ b, b ≠ bz → wm w (fun k => a k x₀ = b₀ ∧ a k u = bu ∧ a k z = b) ≤ 0)
    (projected_v : ∀ b, b ≠ bv → wm w (fun k => a k x₀ = b₀ ∧ a k u = bu ∧ a k v = b) ≤ 0)
    (orthogonal : wm w (fun k => a k z = bz ∧ a k v = bv) ≤ 0) :
    wm w (fun k => a k u = bu) ≤ wm w (fun k => a k x₀ ≠ b₀) := by
  classical
  unfold wm
  apply Finset.sum_le_sum
  intro k _
  by_cases hu : a k u = bu
  · by_cases h₀ : a k x₀ = b₀
    · have hk : w k = 0 := by
        by_cases hz : a k z = bz
        · by_cases hv : a k v = bv
          · exact zero_w_of_wm_le_zero w hw _ orthogonal ⟨hz,hv⟩
          · exact zero_w_of_wm_le_zero w hw _ (projected_v _ hv) ⟨h₀,hu,rfl⟩
        · exact zero_w_of_wm_le_zero w hw _ (projected_z _ hz) ⟨h₀,hu,rfl⟩
      simp [hu,h₀,hk]
    · simp [hu,h₀]
  · by_cases h₀ : a k x₀ = b₀ <;> simp [hu,h₀,hw]

end SingleCopyGisin.HighRank
#print axioms SingleCopyGisin.HighRank.singleton_weight_le_miss

