module

public import SingleCopyGisin
public import DirectedChain

@[expose] public section

open scoped BigOperators
namespace SingleCopyGisin

theorem ghz_weighted_directed_chain (b a : ℕ → ℝ) (m : ℕ) (M : ℝ)
    (hM : 0 ≤ M) (hb0 : ∀ k, 0 ≤ b k) (hb1 : ∀ k, b k ≤ 1)
    (ha0 : ∀ k, 0 ≤ a k) (ha1 : ∀ k, a k ≤ 1)
    (hend : b (m+2) = 1 - b 0) :
    M * b 0 ≤ ∑ k ∈ Finset.range (m+2),
      (M * ((1-a k) * b k) + M * (a k * (1-b (k+1)))) := by
  simp only [← mul_add, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (ghz_directed_chain b a m hb0 hb1 ha0 ha1 hend) hM

theorem ghz_cut_has_partner {I : Type*} [Fintype I] [DecidableEq I]
    (center : I) (c : Cut I) :
    ∃ j : {j : I // j ≠ center},
      (center ∈ c.val ∧ j.val ∉ c.val) ∨ (center ∉ c.val ∧ j.val ∈ c.val) := by
  by_cases hc : center ∈ c.val
  · have he : ∃ j, j ∉ c.val := by
      by_contra hn
      push_neg at hn
      exact c.property.2 (Finset.eq_univ_of_forall hn)
    obtain ⟨j,hj⟩ := he
    have hne : j ≠ center := by intro e; exact hj (e.symm ▸ hc)
    exact ⟨⟨j,hne⟩,Or.inl ⟨hc,hj⟩⟩
  · obtain ⟨j,hj⟩ := c.property.1
    have hne : j ≠ center := by intro e; exact hc (e ▸ hj)
    exact ⟨⟨j,hne⟩,Or.inr ⟨hc,hj⟩⟩

#print axioms ghz_weighted_directed_chain
#print axioms ghz_cut_has_partner
end SingleCopyGisin

