module

public import SingleCopyGisin
public import DirectedChain

@[expose] public section

open scoped BigOperators
namespace SingleCopyGisin

section Mixture
variable {I : Type} [Fintype I] [DecidableEq I]
variable {X A : I → Type} [∀ i, Fintype (A i)]
variable {p : Config X → Config A → ℝ}
variable {J L : Type} [Fintype J] [Fintype L]

/-- Apply one partner's chain per component, then dominate by observable probabilities. -/
theorem ghz_mixture_chain (h : NS2 p) (m : ℕ)
    (xe : Config X) (ye : L → Config A)
    (x₁ x₂ : J → ℕ → Config X) (y₁ y₂ : J → ℕ → Config A)
    (hpart : ∀ l : Fin h.count, ∃ j : J,
      (∑ v, (h.box l).prob xe (ye v)) ≤ ∑ k ∈ Finset.range (m+2),
        ((h.box l).prob (x₁ j k) (y₁ j k) + (h.box l).prob (x₂ j k) (y₂ j k))) :
    (∑ v, p xe (ye v)) ≤ ∑ j, ∑ k ∈ Finset.range (m+2),
      (p (x₁ j k) (y₁ j k) + p (x₂ j k) (y₂ j k)) := by
  classical
  have hp (l : Fin h.count) (x : Config X) (y : Config A) : 0 ≤ (h.box l).prob x y :=
    mul_nonneg ((h.box l).left.nonneg _ _) ((h.box l).right.nonneg _ _)
  calc
    (∑ v, p xe (ye v)) = ∑ l, h.weight l * (∑ v, (h.box l).prob xe (ye v)) :=
      by simp only [h.decomposes, Finset.mul_sum]; rw [Finset.sum_comm]
    _ ≤ ∑ l, h.weight l * ∑ j : J, ∑ k ∈ Finset.range (m+2),
        ((h.box l).prob (x₁ j k) (y₁ j k) + (h.box l).prob (x₂ j k) (y₂ j k)) := by
      apply Finset.sum_le_sum
      intro l _
      obtain ⟨j,hj⟩ := hpart l
      apply mul_le_mul_of_nonneg_left _ (h.weight_nonneg l)
      refine hj.trans (Finset.single_le_sum (f := fun t : J => ∑ k ∈ Finset.range (m+2),
        ((h.box l).prob (x₁ t k) (y₁ t k) + (h.box l).prob (x₂ t k) (y₂ t k)))
        (fun t _ => ?_) (Finset.mem_univ j))
      exact Finset.sum_nonneg fun k _ => add_nonneg (hp _ _ _) (hp _ _ _)
    _ = _ := by
      simp only [Finset.mul_sum, mul_add]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_add_distrib, ← h.decomposes, ← h.decomposes]

end Mixture
#print axioms ghz_mixture_chain
end SingleCopyGisin

