module

public import FinishTaggedFit
public import ReorderPhysicalTriple
public import ReductionToRayAdvance

@[expose] public section

namespace SingleCopyGisin

/-- The next two open coordinates are the retained party and the fresh site.
The other of the old pair is the new distinguished spectator. -/
def nextTripleLayout {n r : ℕ} (e : Fin (3+r) ≃ Fin n) (flip : Bool) :
    Fin (3+r) ≃ Fin n :=
  reorderPhysicalTriple (if flip then reorderPhysicalTriple e (Equiv.swap 0 1) else e)
    (Equiv.swap 1 2)

theorem nextTripleLayout_tags {n r : ℕ} (e : Fin (3+r) ≃ Fin n) (flip : Bool) :
    let e' := nextTripleLayout e flip
    front0 e' = (if flip then front1 e else front0 e) ∧ front1 e' = front2 e ∧
      front2 e' = (if flip then front0 e else front1 e) ∧
      ∀ j : Fin r, e' (Fin.natAdd 3 j) = e (Fin.natAdd 3 j) := by
  cases flip <;> simp [nextTripleLayout,Equiv.swap_apply_def]

theorem advance_ordered_layout {n r k : ℕ} (e : Fin (3+r) ≃ Fin n)
    (ψ : QubitState n) (hψ : Genuine ψ) {S : Finset (Fin n)}
    (W : RayPatch ψ k S (front0 e) (front1 e))
    (hb : front1 e ∉ S) (hnd : ¬ PairD ψ (front0 e) (front1 e)) :
    ∃ c : Fin n, c ≠ front2 e ∧ ¬ PairD ψ c (front2 e) ∧
      Nonempty (RayPatch ψ (k+1) (insert (front1 e) S) c (front2 e)) := by
  let E := taggedSpectatorCoordinates e
  let U := E ⁻¹' W.region
  have hU : IsOpen U := W.isOpen.preimage E.continuous
  have hUn : U.Nonempty := by
    obtain ⟨z,hz⟩ := W.nonempty
    exact ⟨E.symm z,show E (E.symm z) ∈ W.region by rwa [E.apply_symm_apply]⟩
  obtain ⟨flip,η₀,hI,V,hVo,hVn,hV⟩ := exists_oriented_physical_continuation e ψ hψ hnd U hU hUn
  let e' := nextTripleLayout e flip
  obtain ⟨ha,hd,hm,ht⟩ := nextTripleLayout_tags e flip
  have hnd' : ¬ PairD ψ (front0 e') (front1 e') := by
    change front0 e' = _ at ha
    change front1 e' = _ at hd
    rw [ha,hd]
    exact oriented_nonD_next_pair e ψ η₀ flip hI
  let E' := taggedSpectatorCoordinates e'
  let V' := E'.symm ⁻¹' V
  have hV'o : IsOpen V' := hVo.preimage E'.symm.continuous
  have hV'n : V'.Nonempty := by
    obtain ⟨p,hp⟩ := hVn
    exact ⟨E' p,show E'.symm (E' p) ∈ V by rwa [E'.symm_apply_apply]⟩
  have rem (p) (hp : p ∈ V) : ∀ j : Fin r, p.1 j ≠ 0 := by
    obtain ⟨_,u,hu,_,_⟩ := hV p hp
    intro j
    have H := W.nonzero _ hu (tailSite e j)
    rwa [show E (p.1,u) (tailSite e j) = p.1 j from taggedSpectatorJoin_tail e (p.1,u) j] at H
  have hV'pos (z) (hz : z ∈ V') (i : OutsideQubits (front0 e') (front1 e')) : z i ≠ 0 := by
    let p := E'.symm z
    have hp : p ∈ V := hz
    have he : E' p = z := E'.apply_symm_apply z
    rw [← he]
    obtain ⟨j,rfl⟩ := (tripleSpectatorEquiv e').surjective i
    cases j with
    | inl s =>
      cases s
      rw [tripleSpectatorEquiv_source]
      change taggedSpectatorJoin e' p (sourceSite e') ≠ 0
      rw [taggedSpectatorJoin_source]
      exact (hV p hp).1
    | inr j =>
      rw [tripleSpectatorEquiv_tail]
      change taggedSpectatorJoin e' p (tailSite e' j) ≠ 0
      rw [taggedSpectatorJoin_tail]
      exact rem p hp j
  have hpatch : Nonempty (RayPatch ψ (k+1) (insert (front1 e) S) (front0 e') (front1 e')) := by
    refine W.patch_of_fit (front_ne e (by decide)) hb V' hV'o hV'n hV'pos ?_
    intro z hz x' hx'
    let p := E'.symm z
    have hp : p ∈ V := hz
    have he : E' p = z := E'.apply_symm_apply z
    obtain ⟨_,u,hu,hu0,hdet,hL,hP⟩ := hV p hp
    have htail (j : Fin r) := hx' (tailSite e' j)
    have hSource := hx' (sourceSite e')
    rw [← he] at htail hSource
    simp only [show ∀ j, E' p (tailSite e' j) = p.1 j from taggedSpectatorJoin_tail e' p,
      show E' p (sourceSite e') = p.2 from taggedSpectatorJoin_source e' p] at htail hSource
    obtain ⟨x,hx,hxR,C,hCV⟩ := refit_physical_chart e ψ flip p.1 u p.2 hu0 _ htail
      (x' (sourceSite e')) hSource ⟨hdet,hL,hP⟩
    obtain ⟨hActive,hTags⟩ := outsideTagged_oriented_layout e e' ψ flip ha hm ht x x' C hx hCV
    exact ⟨⟨E (p.1,u),hu,x,hxR,C,flip,hActive,hTags⟩⟩
  have hne : front0 e' ≠ front1 e' := front_ne e' (by decide)
  change front1 e' = _ at hd
  exact ⟨front0 e',hd ▸ hne,hd ▸ hnd',hd ▸ hpatch⟩

theorem rayAdvance : RayAdvance := by
  intro n _ ψ hψ k S a b hk hab hb hnd W
  obtain ⟨d,hd⟩ := W.exists_next_fresh hk hb
  have had : a ≠ d := fun H => hd (Finset.mem_insert_of_mem (H ▸ W.active_mem_visited))
  have hbd : b ≠ d := fun H => hd (H ▸ Finset.mem_insert_self b S)
  obtain ⟨e,ha,hb',hc,_⟩ := exists_ordered_three_layout a b d hab had hbd
  change front0 e = a at ha
  change front1 e = b at hb'
  change front2 e = d at hc
  have W' : RayPatch ψ k S (front0 e) (front1 e) := by simpa only [ha,hb'] using W
  obtain ⟨c,hcne,hcn,hcP⟩ := advance_ordered_layout e ψ hψ W'
    (by simpa only [hb'] using hb) (by simpa only [ha,hb'] using hnd)
  exact ⟨c,d,hc ▸ hcne,hd,hc ▸ hcn,by simpa only [hb',hc] using hcP⟩

theorem original_gisin : SingleCopyGisinStatement :=
  original_gisin_from_ray_advance rayAdvance

end SingleCopyGisin
#print axioms SingleCopyGisin.rayAdvance
#print axioms SingleCopyGisin.original_gisin
