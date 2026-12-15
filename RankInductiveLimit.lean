module

public import RankNS2Condition
public import ActualCutModels
public import RankReindexNS

@[expose] public section

namespace SingleCopyGisin
open scoped BigOperators
variable {I : Type} [Fintype I] [DecidableEq I]
variable {X A : I → Type} [∀ i, Fintype (A i)]

/-- On a fixed finite menu of the remaining parties, vanishing normalized
singleton-cut mass forces an exact conditional NS₂ model. The original
finite models may vary with tolerance. -/
theorem condition_ns2_of_arbitrarily_small_singleton
    {P : Config X → Config A → ℝ} (i : I) [∀ j : Apart i, Fintype (X j.val)]
    (u : X i) (b : A i)
    (xRef : Config (fun j : Apart i => X j.val)) (aRef : Config (fun j : Apart i => A j.val))
    (cRef : Cut (Apart i)) (m : ℝ) (hm : 0 < m)
    (ht : ∀ x, ∑ a, P (joinAt i u x) (joinAt i b a) = m)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ h : NS2 P,
      (∑ j, if (h.cut j).val = {i} ∨ (h.cut j).valᶜ = {i} then
        h.weight j * (∑ a, (h.box j).prob (joinAt i u xRef) (joinAt i b a)) else 0) ≤ ε) :
    Nonempty (NS2 (fun x a => P (joinAt i u x) (joinAt i b a) / m)) := by
  classical
  let K := {q : TableCoord (fun j : Apart i => X j.val) (fun j : Apart i => A j.val) → ℝ |
    Nonempty (NS2 (fun x a => q (x,a)))}
  let p (t : TableCoord (fun j : Apart i => X j.val) (fun j : Apart i => A j.val)) :=
    P (joinAt i u t.1) (joinAt i b t.2)/m
  apply FiniteModels.mem_closed_of_arbitrarily_small_remainder K
    (compact_ns2_tables (fun j : Apart i => X j.val) (fun j : Apart i => A j.val)).isClosed p
  intro k
  let δ : ℝ := 1 / ((k : ℝ) + 2)
  have hδ₀ : 0 < δ := by dsimp [δ]; positivity
  have hδ₁ : δ < 1 := (div_lt_iff₀ (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hδ₂ : δ ≤ 1 / ((k : ℝ) + 1) := by
    dsimp [δ]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  obtain ⟨h,hb⟩ := hsmall (m*δ) (mul_pos hm hδ₀)
  obtain ⟨q,hq,hDist⟩ := h.condition_close i u b xRef aRef cRef m δ hm hδ₁ ht hb
  refine ⟨fun t => q t.1 t.2,hq,fun t => ?_⟩
  change |q t.1 t.2 - P (joinAt i u t.1) (joinAt i b t.2)/m| ≤ 1/((k : ℝ)+1)
  rw [abs_sub_comm]
  exact (hDist t.1 t.2).trans hδ₂

end SingleCopyGisin
#print axioms SingleCopyGisin.condition_ns2_of_arbitrarily_small_singleton
