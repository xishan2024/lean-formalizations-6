module

public import RankSingleton

@[expose] public section

namespace SingleCopyGisin.HighRank
open scoped BigOperators

variable {X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]

/-- Product extension of a singleton stochastic response to a distribution
over deterministic assignments of all its finite local settings. -/
noncomputable def strategyWeight (p : X → A → ℝ) (a : X → A) : ℝ := ∏ x, p x (a x)

theorem strategyWeight_total (p : X → A → ℝ) (h : ∀ x, ∑ a, p x a = 1) :
    ∑ a, strategyWeight p a = 1 := by
  simp only [strategyWeight]; rw [← Fintype.prod_sum]
  simp [h]

theorem strategyWeight_nonneg (p : X → A → ℝ) (h : ∀ x b, 0 ≤ p x b) (a : X → A) :
    0 ≤ strategyWeight p a :=
  Finset.prod_nonneg fun x _ => h x (a x)

theorem strategyWeight_marginal (p : X → A → ℝ) (h : ∀ x, ∑ a, p x a = 1)
    (x : X) (b : A) : wm (strategyWeight p) (fun a => a x = b) = p x b := by
  classical
  let q (y : X) (c : A) := if y = x ∧ c ≠ b then 0 else p y c
  have hq (a : X → A) : (∏ y, q y (a y)) = if a x = b then strategyWeight p a else 0 := by
    by_cases ha : a x = b
    · simp only [if_pos ha, strategyWeight]
      apply Finset.prod_congr rfl
      intro y _
      by_cases hy : y = x
      · subst y; simp [q,ha]
      · simp [q,hy]
    · simp only [if_neg ha]
      apply Finset.prod_eq_zero (Finset.mem_univ x)
      simp [q,ha]
  have ht (y : X) : (∑ c, q y c) = if y = x then p x b else 1 := by
    by_cases hy : y = x
    · subst y
      simp only [if_true, q, true_and, ite_not]
      simp
    · simp [q,hy,h]
  unfold wm
  calc
    _ = ∑ a : X → A, ∏ y, q y (a y) := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : a x = b <;> simp [hq,ha]
    _ = ∏ y, ∑ c, q y c := (Fintype.prod_sum _).symm
    _ = p x b := by
      simp_rw [ht]
      simp

variable {L : Type*} [Fintype L]

omit [Fintype X] [DecidableEq X] in
theorem weight_missing_eq_sum (w : L → ℝ) (a : L → X → A) (x : X) (b : A) :
    wm w (fun k => a k x ≠ b) =
      ∑ c ∈ Finset.univ.erase b, wm w (fun k => a k x = c) := by
  classical
  unfold wm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp [eq_comm]

omit [Fintype X] [DecidableEq X] in
/-- The finite setting choice in the E0 part of the proof has only one
two-dimensional chain per other eigenbasis outcome. -/
theorem singleton_weight_le_sum_chain_cost (w : L → ℝ) (hw : ∀ k, 0 ≤ w k)
    (a : L → X → A) (x₀ u z v : X) (b₀ bu bz bv : A) (ε : A → ℝ)
    (projected_z : ∀ b, b ≠ bz → wm w (fun k => a k x₀ = b₀ ∧ a k u = bu ∧ a k z = b) ≤ 0)
    (projected_v : ∀ b, b ≠ bv → wm w (fun k => a k x₀ = b₀ ∧ a k u = bu ∧ a k v = b) ≤ 0)
    (orthogonal : wm w (fun k => a k z = bz ∧ a k v = bv) ≤ 0)
    (chain_cost : ∀ b ≠ b₀, wm w (fun k => a k x₀ = b) ≤ ε b) :
    wm w (fun k => a k u = bu) ≤ ∑ b ∈ Finset.univ.erase b₀, ε b := by
  refine (singleton_weight_le_miss w hw a x₀ u z v b₀ bu bz bv projected_z projected_v orthogonal).trans ?_
  rw [weight_missing_eq_sum]
  exact Finset.sum_le_sum fun b hb => chain_cost b (Finset.ne_of_mem_erase hb)

end SingleCopyGisin.HighRank
#print axioms SingleCopyGisin.HighRank.strategyWeight_marginal
#print axioms SingleCopyGisin.HighRank.singleton_weight_le_sum_chain_cost

