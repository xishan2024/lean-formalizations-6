module

public import RankEq7Equal

@[expose] public section

namespace SingleCopyGisin
open HighRank
open scoped BigOperators
variable {L : Type*} [Fintype L] {k : ℕ}

theorem eq7_one_step_hidden {X : Type*}
    (w : L → ℝ) (hw : ∀ j, 0 ≤ w j)
    (a : L → X → Fin k) (x y : X) (u v : Fin k) (G : L → Prop)
    (c : Fin k → ℝ)
    (H : ∀ b ≠ v, wm w (fun j => a j x = u ∧ a j y = b) ≤ c b) :
    wm w (fun j => G j ∧ a j x = u) ≤
      wm w (fun j => G j ∧ a j y = v) + ∑ b ∈ Finset.univ.erase v, c b := by
  classical
  have A : wm w (fun j => G j ∧ a j x = u) ≤
      wm w (fun j => G j ∧ a j y = v) + wm w (fun j => a j x = u ∧ a j y ≠ v) := by
    unfold wm
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    by_cases hG : G j <;> by_cases hx : a j x = u <;> by_cases hy : a j y = v <;>
      simp [hG,hx,hy,hw]
  have B : wm w (fun j => a j x = u ∧ a j y ≠ v) =
      ∑ b ∈ Finset.univ.erase v, wm w (fun j => a j x = u ∧ a j y = b) := by
    unfold wm
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : a j x = u
    · simp [hj,eq_comm]
    · simp [hj]
  rw [B] at A
  exact A.trans (add_le_add_right (Finset.sum_le_sum fun b hb => H b (Finset.ne_of_mem_erase hb)) _)

/-- The bound is on the whole nonleading outcome, not merely a comparison
to the leading one. The initial and final events are disjoint because they
are different outcomes of the very same setting. Color/number of other
Schmidt coordinates is unrestricted. -/
theorem eq7_hidden_nonleading_bound {X : Type*}
    (w : L → ℝ) (hw : ∀ j, 0 ≤ w j) (a : L → X → Fin k) (S : ℕ → X) (b : ℕ → Fin k)
    (N : ℕ) (hS : S N = S 0) (hb : b 0 ≠ b N)
    (c : ℕ → Fin k → ℝ)
    (H : ∀ j < N, ∀ v ≠ b (j+1),
      wm w (fun l => a l (S j) = b j ∧ a l (S (j+1)) = v) ≤ c j v) :
    wm w (fun l => a l (S 0) = b 0) ≤
      ∑ j ∈ Finset.range N, ∑ v ∈ Finset.univ.erase (b (j+1)), c j v := by
  classical
  let M (j : ℕ) := wm w (fun l => a l (S 0) = b 0 ∧ a l (S j) = b j)
  let C (j : ℕ) := ∑ v ∈ Finset.univ.erase (b (j+1)), c j v
  have H₁ (j : ℕ) (hj : j < N) : M j ≤ M (j+1) + C j :=
    eq7_one_step_hidden w hw a (S j) (S (j+1)) (b j) (b (j+1)) _ (c j) (H j hj)
  have H₂ (j : ℕ) (hj : j ≤ N) : M 0 ≤ M j + ∑ l ∈ Finset.range j, C l := by
    induction j with
    | zero => simp
    | succ j ih =>
      have he := ih (Nat.le_of_succ_le hj)
      have hn := H₁ j (Nat.lt_of_succ_le hj)
      rw [Finset.sum_range_succ]
      linarith
  have HM (l : L) : ¬ (a l (S 0) = b 0 ∧ a l (S N) = b N) := by
    rw [hS]
    exact fun h => hb (h.1.symm.trans h.2)
  have h₀ : M 0 = wm w (fun l => a l (S 0) = b 0) := by
    unfold M wm
    apply Finset.sum_congr rfl
    intro l _
    by_cases h : a l (S 0) = b 0 <;> simp [h]
  have hN : M N = 0 := by simp [M,wm,HM]
  simpa only [h₀,hN,zero_add,M,C] using H₂ N le_rfl

theorem eq7_hidden_bound_actual_cost {X : Type*}
    (w : L → ℝ) (hw : ∀ j, 0 ≤ w j) (a : L → X → Fin k)
    (S : ℕ → X) (R : ℕ → ProjectiveOutcome k)
    (p : Fin k → ℝ) (menu : X → Basis k) (N : ℕ)
    (hS : S N = S 0) (hb : (R 0).2 ≠ (R N).2)
    (hmenu : ∀ j, menu (S j) = (R j).1)
    (overlap : ∀ j < N, ∀ v ≠ (R (j+1)).2,
      wm w (fun l => a l (S j) = (R j).2 ∧ a l (S (j+1)) = v) ≤
        ‖ambientDiagInner p (fun x => (menu (S (j+1))).coef x v) (R j).ray‖^2 /
          schmidtMass p (R j).ray) :
    wm w (fun l => a l (S 0) = (R 0).2) ≤
      ∑ j ∈ Finset.range N, (R j).cost p (R (j+1)) := by
  exact eq7_hidden_nonleading_bound w hw a S (fun j => (R j).2) N hS hb _
    (fun j hj v hv => by simpa only [hmenu] using overlap j hj v hv)

end SingleCopyGisin
#print axioms SingleCopyGisin.eq7_hidden_bound_actual_cost
