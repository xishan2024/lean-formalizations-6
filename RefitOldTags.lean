module

public import TaggedActualPair

@[expose] public section

namespace SingleCopyGisin

/-- Exact tail tags are prescribed by the next event; only the fresh site's
old outcome bra is chosen by the inverse chart. -/
theorem refit_old_tags {r n : ℕ} (e : Fin (3+r) ≃ Fin n)
    (η : Fin r → Fin 2 → ℂ) (u : Fin 2 → ℂ) (hu : u ≠ 0) (tail : Fin r → Basis 2)
    (ht : ∀ i, ∃ c : ℂ, c ≠ 0 ∧ ∀ t, star ((tail i).coef t 1) = c * η i t) :
    ∃ x : OutsideSettings (front0 e) (front1 e),
      (∀ j, x (tailSite e j) = tail j) ∧ RealizesOutside x (taggedSpectatorJoin e (η,u)) := by
  obtain ⟨U,c,hc,hU⟩ := PairFrame.exists_label_one_basis_for_bra u hu
  let x : OutsideSettings (front0 e) (front1 e) :=
    fun j => Sum.elim (fun _ => U) tail ((tripleSpectatorEquiv e).symm j)
  have ht' (j : Fin r) : x (tailSite e j) = tail j := by
    change Sum.elim (fun _ => U) tail ((tripleSpectatorEquiv e).symm (tailSite e j)) = _
    rw [← tripleSpectatorEquiv_tail e j,Equiv.symm_apply_apply]
    rfl
  refine ⟨x,ht',?_⟩
  intro i
  obtain ⟨z,rfl⟩ := (tripleSpectatorEquiv e).surjective i
  cases z with
  | inl s =>
    cases s
    rw [tripleSpectatorEquiv_source,taggedSpectatorJoin_source]
    have h : x (sourceSite e) = U := by
      change Sum.elim (fun _ => U) tail ((tripleSpectatorEquiv e).symm (sourceSite e)) = _
      rw [← tripleSpectatorEquiv_source e,Equiv.symm_apply_apply]
      rfl
    rw [h]
    exact ⟨c,hc,hU⟩
  | inr j =>
    rw [tripleSpectatorEquiv_tail,taggedSpectatorJoin_tail,ht']
    exact ht j

end SingleCopyGisin
#print axioms SingleCopyGisin.refit_old_tags
