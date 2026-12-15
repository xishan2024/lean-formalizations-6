module

public import RefitPhysicalChart

@[expose] public section

namespace SingleCopyGisin

theorem outsideTagged_oriented_layout {n r : ℕ} (e e' : Fin (3+r) ≃ Fin n)
    (ψ : QubitState n) (flip : Bool)
    (hNext : front0 e' = if flip then front1 e else front0 e)
    (hMeasured : front2 e' = if flip then front0 e else front1 e)
    (hTail : ∀ j : Fin r, e' (Fin.natAdd 3 j) = e (Fin.natAdd 3 j))
    (x : OutsideSettings (front0 e) (front1 e))
    (x' : OutsideSettings (front0 e') (front1 e'))
    (chart : PairSchmidtChart (taggedFrame (front0 e) (front1 e) (front_ne e (by decide)) x) (born ψ))
    (hX : ∀ j, x (tailSite e j) = x' (tailSite e' j))
    (hV : (if flip then chart.left else chart.right) = x' (sourceSite e')) :
    let ev := if flip then chart.rotatedEvent else chart.canonicalEvent
    ev.active = front0 e' ∧ OutsideTagged ev x' := by
  let F := taggedFrame (front0 e) (front1 e) (front_ne e (by decide)) x
  have hI (j : Fin r) : (tailSite e' j).val = (tailSite e j).val := hTail j
  have h0 (j : Fin r) : (tailSite e' j).val ≠ front0 e := hI j ▸ (tailSite e j).property.1
  have h1 (j : Fin r) : (tailSite e' j).val ≠ front1 e := hI j ▸ (tailSite e j).property.2
  have hInput (j : Fin r) : F.input (tailSite e' j).val = x' (tailSite e' j) := by
    rw [hI]
    exact (taggedFrame_outside_input _ x (tailSite e j)).trans (hX j)
  cases flip
  · refine ⟨hNext.symm,?_⟩
    intro i
    obtain ⟨j,rfl⟩ := (tripleSpectatorEquiv e').surjective i
    cases j with
    | inl s =>
      cases s
      rw [tripleSpectatorEquiv_source]
      change replaceSite (replaceSite F.input (front0 e) chart.left) (front1 e) chart.right (front2 e') = _ ∧
        replaceSite (replaceSite F.outcome (front0 e) 0) (front1 e) 1 (front2 e') = _
      have H : front2 e' = front1 e := hMeasured
      rw [H]
      exact ⟨by simpa [replaceSite] using (show chart.right = x' (sourceSite e') from hV),
        by simp [replaceSite]⟩
    | inr j =>
      rw [tripleSpectatorEquiv_tail]
      change replaceSite (replaceSite F.input (front0 e) chart.left) (front1 e) chart.right _ = _ ∧
        replaceSite (replaceSite F.outcome (front0 e) 0) (front1 e) 1 _ = _
      simp only [replaceSite_ne _ _ _ _ (h0 j),replaceSite_ne _ _ _ _ (h1 j)]
      exact ⟨hInput j,rfl⟩
  · refine ⟨hNext.symm,?_⟩
    intro i
    obtain ⟨j,rfl⟩ := (tripleSpectatorEquiv e').surjective i
    cases j with
    | inl s =>
      cases s
      rw [tripleSpectatorEquiv_source]
      change replaceSite (replaceSite F.input (front0 e) chart.left) (front1 e) chart.right (front2 e') = _ ∧
        replaceSite (replaceSite F.outcome (front0 e) 1) (front1 e) 1 (front2 e') = _
      have H : front2 e' = front0 e := hMeasured
      rw [H,replaceSite_ne _ _ _ _ (front_ne e (by decide : (0 : Fin 3) ≠ 1)),
          replaceSite_ne _ _ _ _ (front_ne e (by decide : (0 : Fin 3) ≠ 1))]
      exact ⟨by simpa [replaceSite] using (show chart.left = x' (sourceSite e') from hV),
        by simp [replaceSite]⟩
    | inr j =>
      rw [tripleSpectatorEquiv_tail]
      change replaceSite (replaceSite F.input (front0 e) chart.left) (front1 e) chart.right _ = _ ∧
        replaceSite (replaceSite F.outcome (front0 e) 1) (front1 e) 1 _ = _
      simp only [replaceSite_ne _ _ _ _ (h0 j),replaceSite_ne _ _ _ _ (h1 j)]
      exact ⟨hInput j,rfl⟩

end SingleCopyGisin
#print axioms SingleCopyGisin.outsideTagged_oriented_layout
