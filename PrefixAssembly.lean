module

public import PairEdgeConstruction

@[expose] public section

namespace SingleCopyGisin
open scoped BigOperators
variable {n : ℕ} {ψ : QubitState n}

/-- An already compatible history of k edges. The configuration at a stage
    has one open party; a Schmidt swap may make the newly added party open.
    No settings from yet-unrun Eq. (7) tests are recorded here. -/
structure ChainPrefix (ψ : QubitState n) (k : ℕ) where
  event : ℕ → QubitOpen n
  visited : ℕ → Finset (Fin n)
  added : ℕ → Fin n
  starts : visited 0 = {(event 0).active}
  active_mem : ∀ j ≤ k, (event j).active ∈ visited j
  count : ∀ j ≤ k, (visited j).card = j+1
  grows : ∀ j < k, visited (j+1) = insert (added j) (visited j)
  edges : ∀ j < k, Nonempty (PhysicalChainEdge ψ (event j) (event (j+1)) (added j))

namespace ChainPrefix

def start (ψ : QubitState n) (e : QubitOpen n) : ChainPrefix ψ 0 where
  event := fun _ => e
  visited := fun _ => {e.active}
  added := fun _ => e.active
  starts := rfl
  active_mem := fun _ _ => Finset.mem_singleton_self _
  count := fun j hj => by
    have h : j = 0 := by omega
    simp [h]
  grows := fun _ h => (Nat.not_lt_zero _ h).elim
  edges := fun _ h => (Nat.not_lt_zero _ h).elim

theorem PhysicalChainEdge.new_active {e f : QubitOpen n} {b : Fin n}
    (Q : PhysicalChainEdge ψ e f b) : f.active = e.active ∨ f.active = b := by
  rcases Q.new_match with H | H
  · exact Or.inl (H.1.trans Q.current)
  · exact Or.inr (H.1.trans Q.chosen)

def append {k : ℕ} (P : ChainPrefix ψ k) (b : Fin n) (hb : b ∉ P.visited k)
    (e : QubitOpen n) (D : PhysicalChainEdge ψ (P.event k) e b) : ChainPrefix ψ (k+1) where
  event j := if j ≤ k then P.event j else e
  visited j := if j ≤ k then P.visited j else insert b (P.visited k)
  added j := if j < k then P.added j else b
  starts := by simpa using P.starts
  active_mem j hj := by
    by_cases h : j ≤ k
    · simpa [h] using P.active_mem j h
    · simp only [h,if_false]
      rcases PhysicalChainEdge.new_active D with ha | ha
      · exact Finset.mem_insert_of_mem (ha.symm ▸ P.active_mem k le_rfl)
      · exact Finset.mem_insert.mpr (Or.inl ha)
  count j hj := by
    by_cases h : j ≤ k
    · simpa [h] using P.count j h
    · simp only [h,if_false]
      rw [Finset.card_insert_of_notMem hb,P.count k le_rfl]
      omega
  grows j hj := by
    by_cases h : j < k
    · have h₁ : j+1 ≤ k := by omega
      have h₂ : j ≤ k := by omega
      simpa [h₁,h₂,h] using P.grows j h
    · have H : j = k := by omega
      subst j
      simp
  edges j hj := by
    by_cases h : j < k
    · have h₁ : j+1 ≤ k := by omega
      have h₂ : j ≤ k := by omega
      simpa [h₁,h₂,h] using P.edges j h
    · have H : j = k := by omega
      subst j
      simpa using (show Nonempty (PhysicalChainEdge ψ (P.event k) e b) from ⟨D⟩)

theorem append_event_last {k : ℕ} (P : ChainPrefix ψ k) (b : Fin n) (hb)
    (e : QubitOpen n) (D : PhysicalChainEdge ψ (P.event k) e b) :
    (P.append b hb e D).event (k+1) = e := by simp [append]

theorem append_visited_last {k : ℕ} (P : ChainPrefix ψ k) (b : Fin n) (hb)
    (e : QubitOpen n) (D : PhysicalChainEdge ψ (P.event k) e b) :
    (P.append b hb e D).visited (k+1) = insert b (P.visited k) := by simp [append]

theorem exists_unvisited {k : ℕ} (P : ChainPrefix ψ k) (h : k+1 < n) :
    ∃ b : Fin n, b ∉ P.visited k := by
  classical
  by_contra! hh
  have H : P.visited k = Finset.univ :=
    Finset.eq_univ_of_forall hh
  have hc := P.count k le_rfl
  rw [H, Finset.card_univ,Fintype.card_fin] at hc
  omega

theorem witness_of_full_prefix {k : ℕ} (P : ChainPrefix ψ k) (hk : 0 < k) (hfull : k+1 = n) :
    HasFiniteNS2Witness ψ := by
  have H := P.count k le_rfl
  have HF : P.visited k = Finset.univ := Finset.eq_univ_of_card (P.visited k) (H.trans (hfull.trans (Fintype.card_fin n).symm))
  exact qubit_witness_from_nonempty_schmidt_chain ψ P.event P.visited P.added k
    hk P.starts HF (fun j hj => P.active_mem j hj.le) P.grows P.edges

/-- A geometric extension may reconstruct previous compatible projections
    within an admissible patch. The replacement prefix has the same visited
    sites. Only data in the new compatible history enter the final witness. -/
structure Refinement (Admissible : ∀ k, ChainPrefix ψ k → Prop)
    {k : ℕ} (P : ChainPrefix ψ k) where
  representative : ChainPrefix ψ k
  still_admissible : Admissible k representative
  preserves_sites : representative.visited k = P.visited k
  nextParty : Fin n
  fresh : nextParty ∉ representative.visited k
  nextEvent : QubitOpen n
  joins : PhysicalChainEdge ψ (representative.event k) nextEvent nextParty
  survives : Admissible (k+1) (representative.append nextParty fresh nextEvent joins)

/-- Finite recursive assembly given a geometric patch refinement oracle.
    The admissibility predicate can contain the pending non-D pair,
    a nonempty open set of spectator directions, and all prior constraints.
    It need not single out one fixed representative of the open patch. -/
theorem witness_of_refinement_oracle (hn : 2 ≤ n)
    (Admissible : ∀ k, ChainPrefix ψ k → Prop)
    (initial : ∃ P : ChainPrefix ψ 0, Admissible 0 P)
    (extend : ∀ k, k+1 < n → ∀ P : ChainPrefix ψ k, Admissible k P →
      Nonempty (Refinement Admissible P)) : HasFiniteNS2Witness ψ := by
  have H (k : ℕ) (hk : k+1 ≤ n) : ∃ P : ChainPrefix ψ k, Admissible k P := by
    induction k with
    | zero => exact initial
    | succ k ih =>
      obtain ⟨P,hP⟩ := ih (by omega)
      obtain ⟨R⟩ := extend k (by omega) P hP
      exact ⟨R.representative.append R.nextParty R.fresh R.nextEvent R.joins,R.survives⟩
  obtain ⟨P,_⟩ := H (n-1) (by omega)
  exact P.witness_of_full_prefix (by omega) (by omega)

/-- The same assembly when the geometric proof works with nonempty sets of
    admissible histories directly. A set can consist of all past realizations
    satisfying a common set of geometric constraints. -/
theorem witness_of_patch_oracle (hn : 2 ≤ n)
    (Patch : ∀ k, Set (ChainPrefix ψ k)) (initial : (Patch 0).Nonempty)
    (refinePatch : ∀ k, k+1 < n →
      ((Patch k).Nonempty → (Patch (k+1)).Nonempty)) : HasFiniteNS2Witness ψ := by
  have H (k : ℕ) (hk : k+1 ≤ n) : (Patch k).Nonempty := by
    induction k with
    | zero => exact initial
    | succ k ih => exact refinePatch k (by omega) (ih (by omega))
  obtain ⟨P,_⟩ := H (n-1) (by omega)
  exact P.witness_of_full_prefix (by omega) (by omega)

/-- A representative of an open geometric patch remembers the next
    intended pair. Allowed can be the complement of the global PairD
    relation; it is never assumed for older completed edges. -/
structure Marked (ψ : QubitState n) (Allowed : Fin n → Fin n → Prop) (k : ℕ) where
  history : ChainPrefix ψ k
  partner : Fin n
  partner_fresh : partner ∉ history.visited k
  allowed : Allowed (history.event k).active partner

theorem Marked.distinct {Allowed : Fin n → Fin n → Prop} {k : ℕ} (M : Marked ψ Allowed k) :
    (M.history.event k).active ≠ M.partner :=
  fun h => M.partner_fresh (h ▸ M.history.active_mem k le_rfl)

/-- Refit inside the open patch, close the marked pair, and mark the next
    non-D pair. The refit preserves sites and the ordered active pair. -/
structure MarkedRefinement {Allowed : Fin n → Fin n → Prop}
    (Admissible : ∀ k, Marked ψ Allowed k → Prop) {k : ℕ}
    (M : Marked ψ Allowed k) where
  fit : Marked ψ Allowed k
  fit_admissible : Admissible k fit
  keeps_visited : fit.history.visited k = M.history.visited k
  keeps_active : (fit.history.event k).active = (M.history.event k).active
  keeps_partner : fit.partner = M.partner
  event_next : QubitOpen n
  joins : PhysicalChainEdge ψ (fit.history.event k) event_next fit.partner
  partner_next : Fin n
  partner_next_fresh : partner_next ∉ insert fit.partner (fit.history.visited k)
  partner_next_allowed : Allowed event_next.active partner_next
  survives : Admissible (k+1)
    ⟨fit.history.append fit.partner fit.partner_fresh event_next joins,
      partner_next, (fit.history.append_visited_last fit.partner fit.partner_fresh event_next joins).symm ▸
        partner_next_fresh,
      (fit.history.append_event_last fit.partner fit.partner_fresh event_next joins).symm ▸
        partner_next_allowed⟩

def MarkedRefinement.next {Allowed : Fin n → Fin n → Prop}
    {Admissible : ∀ k, Marked ψ Allowed k → Prop} {k : ℕ}
    {M : Marked ψ Allowed k} (D : MarkedRefinement Admissible M) : Marked ψ Allowed (k+1) :=
  ⟨D.fit.history.append D.fit.partner D.fit.partner_fresh D.event_next D.joins,
    D.partner_next,
    (D.fit.history.append_visited_last D.fit.partner D.fit.partner_fresh D.event_next D.joins).symm ▸
      D.partner_next_fresh,
    (D.fit.history.append_event_last D.fit.partner D.fit.partner_fresh D.event_next D.joins).symm ▸
      D.partner_next_allowed⟩

/-- Non-D branch: start with an intended pair, refine while at least two
    unvisited parties remain, and close the last intended pair. -/
theorem witness_of_marked_oracle (hn : 2 ≤ n)
    {Allowed : Fin n → Fin n → Prop} (Admissible : ∀ k, Marked ψ Allowed k → Prop)
    (initial : ∃ M : Marked ψ Allowed 0, Admissible 0 M)
    (advance : ∀ k, k+2 < n → ∀ M : Marked ψ Allowed k, Admissible k M →
      Nonempty (MarkedRefinement Admissible M))
    (close : ∀ k, k+2 = n → ∀ M : Marked ψ Allowed k, Admissible k M →
      ∃ e, Nonempty (PhysicalChainEdge ψ (M.history.event k) e M.partner)) :
    HasFiniteNS2Witness ψ := by
  have H (k : ℕ) (hk : k+2 ≤ n) : ∃ M : Marked ψ Allowed k, Admissible k M := by
    induction k with
    | zero => exact initial
    | succ k ih =>
      obtain ⟨M,hM⟩ := ih (by omega)
      obtain ⟨R⟩ := advance k (by omega) M hM
      exact ⟨R.next,R.survives⟩
  let k := n-2
  have hk : k+2 = n := by dsimp [k]; omega
  obtain ⟨M,hM⟩ := H k hk.le
  obtain ⟨e,⟨D⟩⟩ := close k hk M hM
  exact (M.history.append M.partner M.partner_fresh e D).witness_of_full_prefix (by omega) hk

end ChainPrefix
end SingleCopyGisin

#print axioms SingleCopyGisin.ChainPrefix.witness_of_refinement_oracle
#print axioms SingleCopyGisin.ChainPrefix.witness_of_patch_oracle
#print axioms SingleCopyGisin.ChainPrefix.witness_of_marked_oracle
