module

public import FiniteErrorCuts
public import RankCommonMenu

@[expose] public section

namespace SingleCopyGisin
open scoped BigOperators

section Accounting
variable {I : Type} [Fintype I] [DecidableEq I]
variable {X A : I → Type} [∀ i, Fintype (A i)]

/-- An event with the outcome of one site unobserved. Its measurement setting
    is part of the table coordinate; nonsignalling justifies changing it. -/
structure OpenEvent (X A : I → Type) where
  active : I
  input : Config X
  outcome : Config A

noncomputable def OpenEvent.mass (e : OpenEvent X A) (p : Config X → Config A → ℝ) : ℝ := by
  classical
  exact ∑ a : Config A, if restrict ({e.active}ᶜ : Finset I) a =
      restrict ({e.active}ᶜ : Finset I) e.outcome then p e.input a else 0

theorem OpenEvent.sum_cut_mass (e : OpenEvent X A)
    {p : Config X → Config A → ℝ} (M : NS2 p) :
    e.mass p = ∑ c : Cut I, e.mass (M.cutWeight c) := by
  classical
  unfold OpenEvent.mass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  split <;> simp [M.sum_cutWeight]

theorem compatible_chain_cut_mass {p : Config X → Config A → ℝ} (M : NS2 p)
    (e : ℕ → OpenEvent X A) (T : ℕ → Finset I) (b : ℕ → I) (N : ℕ) (ε : ℝ)
    (hε : 0 ≤ ε) (hfirst : T 0 = { (e 0).active })
    (hparent : ∀ j < N, (e j).active ∈ T j)
    (hT : ∀ j < N, T (j+1) = insert (b j) (T j))
    (htransfer : ∀ j < N, ∀ c : Cut I,
      (e (j+1)).mass (M.cutWeight c) ≤ (e j).mass (M.cutWeight c) + ε)
    (hlocal : ∀ j < N, ∀ c : Cut I, Separates c.val (e j).active (b j) →
      (e (j+1)).mass (M.cutWeight c) ≤ ε) :
    ∀ j ≤ N, ∀ c : Cut I, Splits c.val (T j) →
      (e j).mass (M.cutWeight c) ≤ (j : ℝ) * ε := by
  intro j
  induction j with
  | zero =>
    intro _ c h
    rw [hfirst] at h
    obtain ⟨⟨a,ha,hac⟩, bb,hb,hbc⟩ := h
    rw [Finset.mem_singleton] at ha hb
    exact (hbc (hb.trans ha.symm ▸ hac)).elim
  | succ j ih =>
    intro hj c hc
    have hj' : j < N := by omega
    rw [hT j hj'] at hc
    have H := extend_approx_cut_table (hparent j hj')
      (fun C => (e j).mass (M.cutWeight C))
      (fun C => (e (j+1)).mass (M.cutWeight C)) ((j : ℝ) * ε) ε
      (mul_nonneg (Nat.cast_nonneg _) hε) (ih (by omega))
      (htransfer j hj') (hlocal j hj') c hc
    simpa [Nat.cast_succ, add_mul] using H

/-- Eq. (10): the physical final event is shared by all cuts. -/
theorem compatible_chain_positive_event_bound {p : Config X → Config A → ℝ} (M : NS2 p)
    (e : ℕ → OpenEvent X A) (T : ℕ → Finset I) (b : ℕ → I) (N : ℕ) (ε : ℝ)
    (hε : 0 ≤ ε) (hfirst : T 0 = { (e 0).active }) (hlast : T N = Finset.univ)
    (hparent : ∀ j < N, (e j).active ∈ T j)
    (hT : ∀ j < N, T (j+1) = insert (b j) (T j))
    (htransfer : ∀ j < N, ∀ c : Cut I,
      (e (j+1)).mass (M.cutWeight c) ≤ (e j).mass (M.cutWeight c) + ε)
    (hlocal : ∀ j < N, ∀ c : Cut I, Separates c.val (e j).active (b j) →
      (e (j+1)).mass (M.cutWeight c) ≤ ε) :
    (e N).mass p ≤ (Fintype.card (Cut I) : ℝ) * N * ε := by
  rw [OpenEvent.sum_cut_mass _ M]
  calc
    _ ≤ ∑ _ : Cut I, (N : ℝ)*ε := by
      apply Finset.sum_le_sum
      intro c _
      exact compatible_chain_cut_mass M e T b N ε hε hfirst hparent hT htransfer hlocal
        N le_rfl c (hlast ▸ splits_univ c.property)
    _ = _ := by simp [mul_assoc]
end Accounting
end SingleCopyGisin

#print axioms SingleCopyGisin.compatible_chain_positive_event_bound
