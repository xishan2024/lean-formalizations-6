module
public import PrivateTimeOrderedQubit

@[expose] public section
namespace SingleCopyGisin.TimeOrdered
open scoped BigOperators
variable {I : Type} [Fintype I] [DecidableEq I]
variable {X A : I → Type} [∀ i, Fintype (A i)]

theorem _root_.SingleCopyGisin.OpenEvent.sum_ordered_cut_mass (e : OpenEvent X A)
    {p : Config X → Config A → ℝ} (M : OrderInvariantK2 p) :
    e.mass p = ∑ c : Cut I, e.mass (M.contribution c) := by
  classical
  unfold OpenEvent.mass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  split <;> simp [M.represents]

theorem compatible_ordered_chain_cut_mass {p : Config X → Config A → ℝ} (M : OrderInvariantK2 p)
    (e : ℕ → OpenEvent X A) (T : ℕ → Finset I) (b : ℕ → I) (N : ℕ) (ε : ℝ)
    (hε : 0 ≤ ε) (hfirst : T 0 = { (e 0).active })
    (hparent : ∀ j < N, (e j).active ∈ T j)
    (hT : ∀ j < N, T (j+1) = insert (b j) (T j))
    (htransfer : ∀ j < N, ∀ c : Cut I,
      (e (j+1)).mass (M.contribution c) ≤ (e j).mass (M.contribution c) + ε)
    (hlocal : ∀ j < N, ∀ c : Cut I, Separates c.val (e j).active (b j) →
      (e (j+1)).mass (M.contribution c) ≤ ε) :
    ∀ j ≤ N, ∀ c : Cut I, Splits c.val (T j) →
      (e j).mass (M.contribution c) ≤ (j : ℝ) * ε := by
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
      (fun C => (e j).mass (M.contribution C))
      (fun C => (e (j+1)).mass (M.contribution C)) ((j : ℝ) * ε) ε
      (mul_nonneg (Nat.cast_nonneg _) hε) (ih (by omega))
      (htransfer j hj') (hlocal j hj') c hc
    simpa [Nat.cast_succ, add_mul] using H

/-- Eq. (10): the physical final event is shared by all cuts. -/
theorem compatible_ordered_chain_positive_event_bound {p : Config X → Config A → ℝ} (M : OrderInvariantK2 p)
    (e : ℕ → OpenEvent X A) (T : ℕ → Finset I) (b : ℕ → I) (N : ℕ) (ε : ℝ)
    (hε : 0 ≤ ε) (hfirst : T 0 = { (e 0).active }) (hlast : T N = Finset.univ)
    (hparent : ∀ j < N, (e j).active ∈ T j)
    (hT : ∀ j < N, T (j+1) = insert (b j) (T j))
    (htransfer : ∀ j < N, ∀ c : Cut I,
      (e (j+1)).mass (M.contribution c) ≤ (e j).mass (M.contribution c) + ε)
    (hlocal : ∀ j < N, ∀ c : Cut I, Separates c.val (e j).active (b j) →
      (e (j+1)).mass (M.contribution c) ≤ ε) :
    (e N).mass p ≤ (Fintype.card (Cut I) : ℝ) * N * ε := by
  rw [OpenEvent.sum_ordered_cut_mass _ M]
  calc
    _ ≤ ∑ _ : Cut I, (N : ℝ)*ε := by
      apply Finset.sum_le_sum
      intro c _
      exact compatible_ordered_chain_cut_mass M e T b N ε hε hfirst hparent hT htransfer hlocal
        N le_rfl c (hlast ▸ splits_univ c.property)
    _ = _ := by simp [mul_assoc]

local notation "BA" => (fun _ : I => Fin 2)
theorem _root_.SingleCopyGisin.OpenEvent.ordered_cut_mass_matches {p : BinTable X} (M : OrderInvariantK2 p) (c : Cut I)
    {e f : OpenEvent X BA} (h : e.Matches f) :
    e.mass (M.contribution c) = f.mass (M.contribution c) := by
  obtain ⟨a,x,y⟩ := e
  obtain ⟨b,u,v⟩ := f
  obtain ⟨hh,hx,hy⟩ := h
  change a = b at hh
  subst b
  have iu : replaceSite x a (u a) = u := by
    funext j
    by_cases hj : j = a
    · subst j; simp
    · rw [replaceSite_ne _ _ _ _ hj]; exact hx j hj
  have iv (k : Fin 2) : replaceSite y a k = replaceSite v a k := by
    funext j
    by_cases hj : j = a
    · subst j; simp
    · rw [replaceSite_ne _ _ _ _ hj,replaceSite_ne _ _ _ _ hj]; exact hy j hj
  have H := cut_open_mass_replace_setting M c x y a (x a) (u a)
  rw [replaceSite_ident,iu] at H
  refine H.trans ?_
  simp only [OpenEvent.mass_eq_sum,iv]

theorem _root_.SingleCopyGisin.SchmidtReachable.ordered_cut_mass {p : BinTable X} (M : OrderInvariantK2 p) (c : Cut I)
    {e f : OpenEvent X BA} (h : SchmidtReachable p e f) :
    e.mass (M.contribution c) = f.mass (M.contribution c) := by
  cases h with
  | same h => exact OpenEvent.ordered_cut_mass_matches M c h
  | swap x y a b h₁ h₂ ha hb =>
    exact (OpenEvent.ordered_cut_mass_matches M c h₁).trans
      ((open_event_swap_of_exact_correlation p (M.contribution c) x y a b
        (M.contribution_nonneg c x) (M.contribution_le c x) ha hb).trans
          (OpenEvent.ordered_cut_mass_matches M c h₂).symm)

theorem _root_.SingleCopyGisin.QubitStage.transfer_ordered {p : BinTable X} (M : OrderInvariantK2 p) (c : Cut I)
    {e f : OpenEvent X BA} {b : I} {ε : ℝ} (S : QubitStage p e f b ε) :
    f.mass (M.contribution c) ≤ e.mass (M.contribution c) + ε := by
  rw [← S.finishNew.ordered_cut_mass M c,← OpenEvent.ordered_cut_mass_matches M c S.sameStart,
      ← OpenEvent.ordered_cut_mass_matches M c S.finishOld]
  exact (S.comparePath.transfer_ordered M c S.compareZero).trans (add_le_add_right S.compareCost _)

theorem _root_.SingleCopyGisin.QubitStage.separate_ordered {p : BinTable X} (M : OrderInvariantK2 p) (c : Cut I)
    {e f : OpenEvent X BA} {b : I} {ε : ℝ} (S : QubitStage p e f b ε)
    (hsep : Separates c.val e.active b) : f.mass (M.contribution c) ≤ ε := by
  rw [← S.finishNew.ordered_cut_mass M c]
  have hS : Separates c.val S.frame.first S.frame.second := by
    rwa [S.first_eq,S.second_eq]
  exact (S.closePath.separated_ordered M c hS S.closedLength S.closedSetting S.closedOutcome
    S.closedZero).trans S.closedCost

/-- Eq. (10) from the common finite menus supplied by the physical chain.
    All atom probabilities and the final positive Born event are in the
    same table with every observer's ordered basis labels shared. -/
theorem qubit_ordered_chain_final_bound {p : BinTable X} (M : OrderInvariantK2 p)
    (e : ℕ → OpenEvent X BA) (T : ℕ → Finset I) (b : ℕ → I) (N : ℕ) (ε : ℝ)
    (hε : 0 ≤ ε) (hfirst : T 0 = { (e 0).active }) (hlast : T N = Finset.univ)
    (hparent : ∀ j < N, (e j).active ∈ T j)
    (hT : ∀ j < N, T (j+1) = insert (b j) (T j))
    (stage : ∀ j < N, QubitStage p (e j) (e (j+1)) (b j) ε) :
    (e N).mass p ≤ (Fintype.card (Cut I) : ℝ) * N * ε :=
  compatible_ordered_chain_positive_event_bound M e T b N ε hε hfirst hlast hparent hT
    (fun j hj c => (stage j hj).transfer_ordered M c)
    (fun j hj c => (stage j hj).separate_ordered M c)


#print axioms qubit_ordered_chain_final_bound
end SingleCopyGisin.TimeOrdered
