module

public import TaggedRawBridge

@[expose] public section

namespace SingleCopyGisin

/-- Split the free spectators of the old pair into the indexed tail and
the site that will become the next partner. -/
noncomputable def taggedSpectatorJoin {r n : ℕ} (e : Fin (3+r) ≃ Fin n)
    (p : (Fin r → Fin 2 → ℂ) × (Fin 2 → ℂ)) : OutsideBras (front0 e) (front1 e) :=
  fun i => Sum.elim (fun _ => p.2) p.1 ((tripleSpectatorEquiv e).symm i)

@[simp] theorem taggedSpectatorJoin_source {r n : ℕ} (e : Fin (3+r) ≃ Fin n)
    (p : (Fin r → Fin 2 → ℂ) × (Fin 2 → ℂ)) :
    taggedSpectatorJoin e p (sourceSite e) = p.2 := by
  unfold taggedSpectatorJoin
  rw [← tripleSpectatorEquiv_source e,Equiv.symm_apply_apply]
  rfl

@[simp] theorem taggedSpectatorJoin_tail {r n : ℕ} (e : Fin (3+r) ≃ Fin n)
    (p : (Fin r → Fin 2 → ℂ) × (Fin 2 → ℂ)) (j : Fin r) :
    taggedSpectatorJoin e p (tailSite e j) = p.1 j := by
  unfold taggedSpectatorJoin
  rw [← tripleSpectatorEquiv_tail e j,Equiv.symm_apply_apply]
  rfl

noncomputable def taggedSpectatorCoordinates {r n : ℕ} (e : Fin (3+r) ≃ Fin n) :
    ((Fin r → Fin 2 → ℂ) × (Fin 2 → ℂ)) ≃ₜ OutsideBras (front0 e) (front1 e) where
  toFun := taggedSpectatorJoin e
  invFun := fun z => (fun j => z (tailSite e j),z (sourceSite e))
  left_inv := by
    intro p
    apply Prod.ext
    · funext j
      exact taggedSpectatorJoin_tail e p j
    · exact taggedSpectatorJoin_source e p
  right_inv := by
    intro z
    funext i
    obtain ⟨x,rfl⟩ := (tripleSpectatorEquiv e).surjective i
    cases x with
    | inl u => cases u; exact taggedSpectatorJoin_source e _
    | inr j => exact taggedSpectatorJoin_tail e _ j
  continuous_toFun := by
    apply continuous_pi
    intro i
    change Continuous (fun p : (Fin r → Fin 2 → ℂ) × (Fin 2 → ℂ) =>
      Sum.elim (fun _ => p.2) p.1 ((tripleSpectatorEquiv e).symm i))
    cases (tripleSpectatorEquiv e).symm i with
    | inl _ => exact continuous_snd
    | inr j => exact (continuous_apply j).comp continuous_fst
  continuous_invFun := (continuous_pi (fun j => continuous_apply (tailSite e j))).prodMk
    (continuous_apply (sourceSite e))

end SingleCopyGisin
#print axioms SingleCopyGisin.taggedSpectatorCoordinates
