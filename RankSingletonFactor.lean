module

public import RankCutDelete

@[expose] public section

namespace SingleCopyGisin
open scoped BigOperators
variable {I : Type} [Fintype I] [DecidableEq I]
variable {X A : I → Type} [∀ i, Fintype (A i)]

private def singletonFactorAway (S : Finset I) (i : I) (hi : i ∈ S)
    (hsolo : ∀ j ∈ S, j = i) :
    Apart i ≃ (↑(Sᶜ : Finset I) : Type) where
  toFun j := ⟨j.val,Finset.mem_compl.mpr (fun hm => j.property (hsolo j.val hm))⟩
  invFun j := ⟨j.val,fun h => Finset.mem_compl.mp j.property (h.symm ▸ hi)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The opposite group's box does not depend on the selected singleton local
measurement or its outcome; the singleton response has total one. -/
theorem Component.factor_left_singleton (c : Cut I) (Q : Component X A c)
    (i : I) (hC : c.val = {i}) (xRef : Config (fun j : Apart i => X j.val))
    (aRef : Config (fun j : Apart i => A j.val)) :
    ∃ (p : X i → A i → ℝ)
      (R : Box (fun j : Apart i => X j.val) (fun j : Apart i => A j.val)),
      (∀ x a, 0 ≤ p x a) ∧ (∀ x, ∑ a, p x a = 1) ∧
      ∀ u b x a, Q.prob (joinAt i u x) (joinAt i b a) = p u b * R.prob x a := by
  have hi : i ∈ c.val := hC ▸ Finset.mem_singleton_self i
  have hsolo (j : I) (hj : j ∈ c.val) : j = i := Finset.mem_singleton.mp (hC ▸ hj)
  let e := singletonFactorAway c.val i hi hsolo
  let q := Q.right.reindexParties e
  let p (u : X i) (b : A i) := Q.left.prob
    (restrict c.val (joinAt i u xRef)) (restrict c.val (joinAt i b aRef))
  have H (D : I → Type) (v : D i) (f g : Config (fun j : Apart i => D j.val)) :
      restrict c.val (joinAt i v f) = restrict c.val (joinAt i v g) := by
    funext j
    have hji := hsolo j.val j.property
    change joinAt i v f j.val = joinAt i v g j.val
    rw [hji,joinAt_self,joinAt_self]
  let EA : A i ≃ ((j : c.val) → A j.val) :=
    { toFun := fun a => restrict c.val (joinAt i a aRef)
      invFun := fun a => a ⟨i,hi⟩
      left_inv := fun a => joinAt_self i a aRef
      right_inv := fun a => by
        funext j
        have hji : j = ⟨i,hi⟩ := Subtype.ext (hsolo j.val j.property)
        subst j
        exact joinAt_self i _ aRef }
  refine ⟨p,q,fun _ _ => Q.left.nonneg _ _,?_ ,?_⟩
  · intro u
    exact (EA.sum_comp (Q.left.prob (restrict c.val (joinAt i u xRef)))).trans (Q.left.total _)
  · intro u b x a
    have H₂ (D : I → Type) (v : D i) (f : Config (fun j : Apart i => D j.val)) :
        restrict c.valᶜ (joinAt i v f) =
          reindexConfig (fun j : (c.valᶜ : Finset I) => D j.val) e f := by
      funext j
      obtain ⟨k,rfl⟩ := e.surjective j
      erw [reindexConfig, Equiv.piCongrLeft_apply_apply]
      exact joinAt_other i v f k
    unfold Component.prob
    rw [H X u x xRef,H A b a aRef,H₂ X u x,H₂ A b a]
    rfl

theorem Component.factor_singleton (c : Cut I) (Q : Component X A c)
    (i : I) (hC : c.val = {i} ∨ c.valᶜ = {i})
    (xRef : Config (fun j : Apart i => X j.val)) (aRef : Config (fun j : Apart i => A j.val)) :
    ∃ (p : X i → A i → ℝ)
      (R : Box (fun j : Apart i => X j.val) (fun j : Apart i => A j.val)),
      (∀ x a, 0 ≤ p x a) ∧ (∀ x, ∑ a, p x a = 1) ∧
      ∀ u b x a, Q.prob (joinAt i u x) (joinAt i b a) = p u b * R.prob x a := by
  rcases hC with hl | hr
  · exact Q.factor_left_singleton c i hl xRef aRef
  · obtain ⟨p,R,hp,ht,H⟩ := Q.flip.factor_left_singleton (flipCut c) i hr xRef aRef
    exact ⟨p,R,hp,ht,by simpa only [Component.flip_prob] using H⟩

end SingleCopyGisin
#print axioms SingleCopyGisin.Component.factor_singleton
