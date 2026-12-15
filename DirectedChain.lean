module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic

@[expose] public section

open scoped BigOperators
namespace SingleCopyGisin

private def chainPrefix (b : ℕ → ℝ) : ℕ → ℝ
  | 0 => b 0
  | k+1 => chainPrefix b k * b (k+1)

private theorem chainPrefix_bounds (b : ℕ → ℝ)
    (h0 : ∀ k, 0 ≤ b k) (h1 : ∀ k, b k ≤ 1) (k : ℕ) :
    0 ≤ chainPrefix b k ∧ chainPrefix b k ≤ 1 ∧
      chainPrefix b k ≤ b k ∧ chainPrefix b k ≤ b 0 := by
  induction k with
  | zero => exact ⟨h0 0, h1 0, le_rfl, le_rfl⟩
  | succ k ih =>
    change 0 ≤ chainPrefix b k * b (k+1) ∧ chainPrefix b k * b (k+1) ≤ 1 ∧
      chainPrefix b k * b (k+1) ≤ b (k+1) ∧ chainPrefix b k * b (k+1) ≤ b 0
    obtain ⟨hn, ho, _, hf⟩ := ih
    have h := mul_le_of_le_one_left (h0 (k+1)) ho
    exact ⟨mul_nonneg hn (h0 _), h.trans (h1 _), h,
      (mul_le_of_le_one_right hn (h1 _)).trans hf⟩

theorem ghz_directed_chain (b a : ℕ → ℝ) (m : ℕ)
    (hb0 : ∀ k, 0 ≤ b k) (hb1 : ∀ k, b k ≤ 1)
    (ha0 : ∀ k, 0 ≤ a k) (ha1 : ∀ k, a k ≤ 1)
    (hend : b (m+2) = 1 - b 0) :
    b 0 ≤ ∑ k ∈ Finset.range (m+2),
      ((1-a k) * b k + a k * (1-b (k+1))) := by
  let f : ℕ → ℝ := fun k => b k * (1 - b (k+1))
  have hprefix (n : ℕ) : b 0 ≤ (∑ k ∈ Finset.range n, f k) + chainPrefix b n := by
    induction n with
    | zero => simp [chainPrefix]
    | succ n ih =>
      rw [Finset.sum_range_succ]
      change b 0 ≤ (∑ k ∈ Finset.range n, f k) + f n + chainPrefix b n * b (n+1)
      have h := mul_le_mul_of_nonneg_right (chainPrefix_bounds b hb0 hb1 n).2.2.1
        (sub_nonneg.mpr (hb1 (n+1)))
      change chainPrefix b n * (1 - b (n+1)) ≤ f n at h
      linarith
  have hlast : chainPrefix b (m+1) ≤ f (m+1) := by
    change chainPrefix b m * b (m+1) ≤ b (m+1) * (1-b (m+2))
    rw [hend]
    have h := mul_le_mul_of_nonneg_right (chainPrefix_bounds b hb0 hb1 m).2.2.2 (hb0 (m+1))
    linarith
  calc
    b 0 ≤ ∑ k ∈ Finset.range (m+2), f k := by
      rw [show m+2 = (m+1)+1 by omega, Finset.sum_range_succ]
      exact (hprefix (m+1)).trans (add_le_add_right hlast _)
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro k _
      have h₁ : f k ≤ b k := mul_le_of_le_one_right (hb0 k) (by linarith [hb0 (k+1)])
      have h₂ : f k ≤ 1-b (k+1) := mul_le_of_le_one_left (sub_nonneg.mpr (hb1 (k+1))) (hb1 k)
      have h₃ := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr (ha1 k))
      have h₄ := mul_le_mul_of_nonneg_left h₂ (ha0 k)
      linarith

#print axioms ghz_directed_chain
end SingleCopyGisin

