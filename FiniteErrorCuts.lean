module

public import SingleCopyGisin

@[expose] public section

namespace SingleCopyGisin
open scoped BigOperators

section FiniteErrorCuts

variable {I : Type} [Fintype I] [DecidableEq I]

theorem extend_approx_cut_table {T : Finset I} {a b : I} (ha : a ∈ T)
    (old next : Cut I → ℝ) (E ε : ℝ) (hE : 0 ≤ E)
    (hold : ∀ c : Cut I, Splits c.val T → old c ≤ E)
    (htransfer : ∀ c, next c ≤ old c+ε)
    (hlocal : ∀ c : Cut I, Separates c.val a b → next c ≤ ε) :
    ∀ c : Cut I, Splits c.val (insert b T) → next c ≤ E+ε := by
  intro c h
  rcases (splits_insert_iff ha).mp h with ho | hl
  · exact (htransfer c).trans (add_le_add_left (hold c ho) ε)
  · exact (hlocal c hl).trans (le_add_of_nonneg_left hE)

/-- For a fixed event p, small per-cut estimates on all cuts contradict
the decomposition, irrespective of the hidden-variable cardinality. -/
theorem exclusion_of_fixed_positive_event (p : ℝ) (hp : 0 < p) (steps : ℕ)
    (h : ∀ ε : ℝ, ε > 0 → ∃ q : Cut I → ℝ,
      p = ∑ c, q c ∧ ∀ c : Cut I, Splits c.val Finset.univ → q c ≤ (steps : ℝ)*ε) :
    False := by
  classical
  let C := (Fintype.card (Cut I) : ℝ)*(steps : ℝ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let ε := p/(C+1)
  have hε : 0 < ε := div_pos hp (by linarith)
  obtain ⟨q,hq,hcut⟩ := h ε hε
  have hb : p ≤ C*ε := by
    rw [hq]
    calc
      _ ≤ ∑ _ : Cut I, (steps : ℝ)*ε :=
        Finset.sum_le_sum (fun c _ => hcut c (splits_univ c.property))
      _ = _ := by simp [C, mul_assoc]
  have ht : (C+1)*ε = p := by rw [mul_comm]; exact div_mul_cancel₀ _ (by linarith)
  linarith

#print axioms extend_approx_cut_table
#print axioms exclusion_of_fixed_positive_event
end FiniteErrorCuts

end SingleCopyGisin

