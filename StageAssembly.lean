module

public import PairPaths

@[expose] public section

namespace SingleCopyGisin
open scoped BigOperators
set_option linter.unusedSectionVars false
variable {I : Type} [Fintype I] [DecidableEq I]
variable {X : I → Type}
local notation "A" => (fun _ : I => Fin 2)

/-- Representatives of the same open event can differ in both the setting
    and the ignored outcome at the unobserved party. -/
def OpenEvent.Matches (e f : OpenEvent X A) : Prop :=
  e.active = f.active ∧
    (∀ i, i ≠ e.active → e.input i = f.input i) ∧
    (∀ i, i ≠ e.active → e.outcome i = f.outcome i)

theorem OpenEvent.Matches.symm {e f : OpenEvent X A} (h : e.Matches f) : f.Matches e :=
  ⟨h.1.symm,fun i hi => (h.2.1 i (fun he => hi (he.trans h.1))).symm,
    fun i hi => (h.2.2 i (fun he => hi (he.trans h.1))).symm⟩

theorem OpenEvent.Matches.trans {e f g : OpenEvent X A} (h : e.Matches f) (k : f.Matches g) :
    e.Matches g :=
  ⟨h.1.trans k.1,fun i hi => (h.2.1 i hi).trans (k.2.1 i (fun he => hi (he.trans h.1.symm))),
    fun i hi => (h.2.2 i hi).trans (k.2.2 i (fun he => hi (he.trans h.1.symm)))⟩

theorem OpenEvent.cut_mass_matches {p : BinTable X} (M : NS2 p) (c : Cut I)
    {e f : OpenEvent X A} (h : e.Matches f) :
    e.mass (M.cutWeight c) = f.mass (M.cutWeight c) := by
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

/-- Changing which party is unobserved at a perfectly correlated outcome
    preserves every actual grouped cut mass, not only the observed sum. -/
inductive SchmidtReachable (p : BinTable X) : OpenEvent X A → OpenEvent X A → Type
  | same {e f} : e.Matches f → SchmidtReachable p e f
  | swap {e f} (x : Config X) (y : Config A) (a b : I) :
      e.Matches ⟨a,x,y⟩ → f.Matches ⟨b,x,y⟩ →
      (∀ u : Fin 2, u ≠ y a → p x (replaceSite y a u) = 0) →
      (∀ v : Fin 2, v ≠ y b → p x (replaceSite y b v) = 0) →
      SchmidtReachable p e f

theorem SchmidtReachable.cut_mass {p : BinTable X} (M : NS2 p) (c : Cut I)
    {e f : OpenEvent X A} (h : SchmidtReachable p e f) :
    e.mass (M.cutWeight c) = f.mass (M.cutWeight c) := by
  cases h with
  | same h => exact OpenEvent.cut_mass_matches M c h
  | swap x y a b h₁ h₂ ha hb =>
    exact (OpenEvent.cut_mass_matches M c h₁).trans
      ((open_event_swap_of_exact_correlation p (M.cutWeight c) x y a b
        (M.cutWeight_nonneg c x) (M.cutWeight_le c x) ha hb).trans
          (OpenEvent.cut_mass_matches M c h₂).symm)

/-- Two cut-independent physical Born paths for one added edge. Eq. (4)
    ends at the other outcome of the same Schmidt basis. Eq. (5) ends
    at the previously fixed direction. Both start at the selected
    least-probable Schmidt outcome. -/
structure QubitStage (p : BinTable X) (e f : OpenEvent X A) (b : I) (ε : ℝ) where
  frame : PairFrame X
  first_eq : frame.first = e.active
  second_eq : frame.second = b
  closePath : frame.Path
  comparePath : frame.Path
  sameStart : (comparePath.Event 0).Matches (closePath.Event 0)
  finishOld : (comparePath.Event comparePath.length).Matches e
  finishNew : SchmidtReachable p (closePath.Event 0) f
  closedLength : 2 ≤ closePath.length
  closedSetting : closePath.bSetting closePath.length = closePath.bSetting 0
  closedOutcome : closePath.bOutcome closePath.length = 1 - closePath.bOutcome 0
  closedZero : ∀ j < closePath.length, closePath.firstMismatch p j = 0
  compareZero : ∀ j < comparePath.length, comparePath.firstMismatch p j = 0
  closedCost : ∑ j ∈ Finset.range closePath.length, closePath.nextMismatch p j ≤ ε
  compareCost : ∑ j ∈ Finset.range comparePath.length, comparePath.nextMismatch p j ≤ ε

theorem QubitStage.transfer {p : BinTable X} (M : NS2 p) (c : Cut I)
    {e f : OpenEvent X A} {b : I} {ε : ℝ} (S : QubitStage p e f b ε) :
    f.mass (M.cutWeight c) ≤ e.mass (M.cutWeight c) + ε := by
  rw [← S.finishNew.cut_mass M c,← OpenEvent.cut_mass_matches M c S.sameStart,
      ← OpenEvent.cut_mass_matches M c S.finishOld]
  exact (S.comparePath.transfer M c S.compareZero).trans (add_le_add_right S.compareCost _)

theorem QubitStage.separate {p : BinTable X} (M : NS2 p) (c : Cut I)
    {e f : OpenEvent X A} {b : I} {ε : ℝ} (S : QubitStage p e f b ε)
    (hsep : Separates c.val e.active b) : f.mass (M.cutWeight c) ≤ ε := by
  rw [← S.finishNew.cut_mass M c]
  have hS : Separates c.val S.frame.first S.frame.second := by
    rwa [S.first_eq,S.second_eq]
  exact (S.closePath.separated M c hS S.closedLength S.closedSetting S.closedOutcome
    S.closedZero).trans S.closedCost

/-- Eq. (10) from the common finite menus supplied by the physical chain.
    All atom probabilities and the final positive Born event are in the
    same table with every observer's ordered basis labels shared. -/
theorem qubit_chain_final_bound {p : BinTable X} (M : NS2 p)
    (e : ℕ → OpenEvent X A) (T : ℕ → Finset I) (b : ℕ → I) (N : ℕ) (ε : ℝ)
    (hε : 0 ≤ ε) (hfirst : T 0 = { (e 0).active }) (hlast : T N = Finset.univ)
    (hparent : ∀ j < N, (e j).active ∈ T j)
    (hT : ∀ j < N, T (j+1) = insert (b j) (T j))
    (stage : ∀ j < N, QubitStage p (e j) (e (j+1)) (b j) ε) :
    (e N).mass p ≤ (Fintype.card (Cut I) : ℝ) * N * ε :=
  compatible_chain_positive_event_bound M e T b N ε hε hfirst hlast hparent hT
    (fun j hj c => (stage j hj).transfer M c)
    (fun j hj c => (stage j hj).separate M c)

end SingleCopyGisin

#print axioms SingleCopyGisin.qubit_chain_final_bound
