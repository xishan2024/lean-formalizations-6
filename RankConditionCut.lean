module

public import RankRelabel

@[expose] public section

namespace SingleCopyGisin
open scoped BigOperators
variable {I : Type} [Fintype I] [DecidableEq I]
variable {X A : I → Type} [∀ i, Fintype (A i)]

def awayCut (S : Finset I) (i : I) : Finset (Apart i) :=
  Finset.univ.filter fun j => j.val ∈ S

@[simp] theorem mem_awayCut (S : Finset I) (i : I) (j : Apart i) :
    j ∈ awayCut S i ↔ j.val ∈ S := by simp [awayCut]

private def leftEq (S : Finset I) (i : I) (hi : i ∈ S) :
    (↑(awayCut S i) : Type) ≃ Apart (⟨i,hi⟩ : S) where
  toFun x := ⟨⟨x.val.val,(mem_awayCut S i x.val).mp x.property⟩,fun E => x.val.property (congrArg Subtype.val E)⟩
  invFun y := ⟨⟨y.val.val,fun E => y.property (Subtype.ext E)⟩, by simp [y.val.property]⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def rightEq (S : Finset I) (i : I) (hi : i ∈ S) :
    (↑((awayCut S i)ᶜ : Finset (Apart i)) : Type) ≃ (↑(Sᶜ : Finset I) : Type) where
  toFun x := ⟨x.val.val,Finset.mem_compl.mpr fun h =>
    Finset.mem_compl.mp x.property ((mem_awayCut S i x.val).mpr h)⟩
  invFun y := ⟨⟨y.val,fun E => Finset.mem_compl.mp y.property (E.symm ▸ hi)⟩,
    Finset.mem_compl.mpr fun h => Finset.mem_compl.mp y.property ((mem_awayCut S i _).mp h)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem awayCut_proper_of_left (c : Cut I) (i : I) (hi : i ∈ c.val)
    (hL : ∃ j ∈ c.val, j ≠ i) : Proper (awayCut c.val i) := by
  classical
  obtain ⟨j,hj,hji⟩ := hL
  refine ⟨⟨⟨j,hji⟩,(mem_awayCut c.val i _).mpr hj⟩,?_⟩
  obtain ⟨k,hk⟩ : ∃ k, k ∉ c.val := by
    by_contra! h
    exact c.property.2 (Finset.eq_univ_of_forall h)
  intro e
  have hki : k ≠ i := fun E => hk (E.symm ▸ hi)
  exact hk ((mem_awayCut c.val i ⟨k,hki⟩).mp (e ▸ Finset.mem_univ _))

private theorem reindex_left_restrict (D : I → Type) (S : Finset I) (i : I) (hi : i ∈ S)
    (x : Config (fun j : Apart i => D j.val)) :
    reindexConfig (fun j : Apart (⟨i,hi⟩ : S) => D j.val.val) (leftEq S i hi)
      (restrict (awayCut S i) x) =
      fun j : Apart (⟨i,hi⟩ : S) => x ⟨j.val.val, fun E => j.property (Subtype.ext E)⟩ := by
  funext j
  obtain ⟨k,rfl⟩ := (leftEq S i hi).surjective j
  erw [reindexConfig, Equiv.piCongrLeft_apply_apply]
  rfl

private theorem restrict_join_left (D : I → Type) (S : Finset I) (i : I) (hi : i ∈ S)
    (a : D i) (x : Config (fun j : Apart i => D j.val)) :
    restrict S (joinAt i a x) =
      joinAt (D := fun j : S => D j.val) ⟨i,hi⟩ a
        (reindexConfig (fun j : Apart (⟨i,hi⟩ : S) => D j.val.val) (leftEq S i hi)
          (restrict (awayCut S i) x)) := by
  funext j
  rw [reindex_left_restrict]
  by_cases hj : j.val = i
  · have h : j = ⟨i,hi⟩ := Subtype.ext hj
    subst j
    change joinAt i a x i = _
    rw [joinAt_self,joinAt_self]
  · change joinAt i a x j.val = _
    rw [joinAt_other (D := D) i a x ⟨j.val,hj⟩]
    rw [joinAt_other (D := fun j : S => D j.val) ⟨i,hi⟩ a _
      ⟨j,fun E => hj (congrArg Subtype.val E)⟩]

private theorem restrict_join_right (D : I → Type) (S : Finset I) (i : I) (hi : i ∈ S)
    (a : D i) (x : Config (fun j : Apart i => D j.val)) :
    restrict Sᶜ (joinAt i a x) =
      reindexConfig (fun j : (Sᶜ : Finset I) => D j.val) (rightEq S i hi)
        (restrict (awayCut S i)ᶜ x) := by
  funext j
  obtain ⟨k,rfl⟩ := (rightEq S i hi).surjective j
  erw [reindexConfig,Equiv.piCongrLeft_apply_apply]
  exact joinAt_other i a x k.val

/-- Every non-singleton cut component whose left side contains the deleted
party remains an actual NS₂ component after conditioning, with one scalar
event weight independent of the remaining parties' settings. -/
theorem conditioned_component_left (c : Cut I) (q : Component X A c) (i : I) (hi : i ∈ c.val)
    (hL : ∃ j ∈ c.val, j ≠ i) (u : X i) (b : A i)
    (xRef : Config (fun j : Apart (⟨i,hi⟩ : c.val) => X j.val.val)) :
    let m := conditionedWeight q.left (⟨i,hi⟩ : c.val) u b xRef
    (m = 0 ∧ ∀ x a, q.prob (joinAt i u x) (joinAt i b a) = 0) ∨
    ∃ r : Component (fun j : Apart i => X j.val) (fun j : Apart i => A j.val)
      (⟨awayCut c.val i,awayCut_proper_of_left c i hi hL⟩ : Cut (Apart i)),
      0 < m ∧ ∀ x a, q.prob (joinAt i u x) (joinAt i b a) = m * r.prob x a := by
  classical
  dsimp only
  let m := conditionedWeight q.left (⟨i,hi⟩ : c.val) u b xRef
  by_cases hm : m = 0
  · refine Or.inl ⟨hm,fun x a => ?_⟩
    unfold Component.prob
    rw [restrict_join_left X c.val i hi,restrict_join_left A c.val i hi]
    change conditionedProb q.left (⟨i,hi⟩ : c.val) u b _ _ * _ = 0
    rw [conditionedProb_eq_zero_of_no_weight q.left (⟨i,hi⟩ : c.val) u b xRef _ _ hm,zero_mul]
  · have hp : 0 < m := lt_of_le_of_ne (conditionedWeight_nonneg q.left _ u b xRef) (Ne.symm hm)
    let r : Component (fun j : Apart i => X j.val) (fun j : Apart i => A j.val)
      (⟨awayCut c.val i,awayCut_proper_of_left c i hi hL⟩ : Cut (Apart i)) :=
      ⟨(conditionedBox q.left (⟨i,hi⟩ : c.val) u b xRef hp).reindexParties (leftEq c.val i hi),
        q.right.reindexParties (rightEq c.val i hi)⟩
    refine Or.inr ⟨r,hp,fun x a => ?_⟩
    unfold Component.prob
    rw [restrict_join_left X c.val i hi,restrict_join_left A c.val i hi,
      restrict_join_right X c.val i hi,restrict_join_right A c.val i hi]
    change _ = m * ((_ / m) * _)
    field_simp [hm]
    rfl

end SingleCopyGisin
#print axioms SingleCopyGisin.conditioned_component_left
