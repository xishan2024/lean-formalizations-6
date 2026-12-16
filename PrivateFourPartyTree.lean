module
public import PrivateFourPartyNetwork

@[expose] public section
namespace SingleCopyGisin.Svetlichny.PrivateFourParty
noncomputable section
variable {I : Type}

private def Reach (E : I → I → Prop) (root : I) : ℕ → I → Prop
  | 0, i => root = i
  | n+1, i => ∃ j, Reach E root n j ∧ E j i

private theorem reach_of_connection {E : I → I → Prop} {root i : I}
    (h : Relation.ReflTransGen E root i) : ∃ n, Reach E root n i := by
  induction h with
  | refl => exact ⟨0,rfl⟩
  | tail h₁ h₂ ih => obtain ⟨n,hn⟩ := ih; exact ⟨n+1,_,hn,h₂⟩

/-- A rooted tree of overlap edges: every nonroot vertex has one
chosen preceding vertex of strictly lower depth; the root has depth zero.
Tree transfers therefore use actual overlap edges and no cycles. -/
structure OverlapTree (E : I → I → Prop) (root : I) where
  depth : I → ℕ
  parent : I → I
  root_depth : depth root = 0
  parent_edge : ∀ i, i ≠ root → E (parent i) i
  parent_lower : ∀ i, i ≠ root → depth (parent i) < depth i

def OverlapTree.edge {E : I → I → Prop} {root : I} (T : OverlapTree E root) (i j : I) :=
  (j ≠ root ∧ T.parent j = i) ∨ (i ≠ root ∧ T.parent i = j)

theorem OverlapTree.symmetric {E : I → I → Prop} {root : I} (T : OverlapTree E root)
    (i j : I) : T.edge i j → T.edge j i := Or.symm

theorem OverlapTree.subset {E : I → I → Prop} {root : I} (T : OverlapTree E root)
    (hs : ∀ i j, E i j → E j i) (i j : I) (he : T.edge i j) : E i j := by
  rcases he with ⟨h,hp⟩|⟨h,hp⟩
  · rw [← hp]; exact T.parent_edge j h
  · apply hs; rw [← hp]; exact T.parent_edge i h

theorem OverlapTree.connected {E : I → I → Prop} {root : I} (T : OverlapTree E root) (i : I) :
    Relation.ReflTransGen T.edge root i := by
  induction h : T.depth i using Nat.strong_induction_on generalizing i with
  | h k ih =>
      by_cases he : i = root
      · subst i; exact .refl
      · exact (ih (T.depth (T.parent i)) (h ▸ T.parent_lower i he) (T.parent i) rfl).tail
          (Or.inl ⟨he,rfl⟩)

theorem overlap_tree (E : I → I → Prop) (root : I) (hc : ∀ i, Relation.ReflTransGen E root i) :
    Nonempty (OverlapTree E root) := by
  classical
  let h := fun i => reach_of_connection (hc i)
  let d := fun i => Nat.find (h i)
  have h₀ : d root = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' (h root) (show Reach E root 0 root from rfl))
  have H (i : I) : i ≠ root → ∃ j, E j i ∧ d j < d i := by
    intro hi
    have hh := Nat.find_spec (h i)
    change Reach E root (d i) i at hh
    cases hd : d i with
    | zero =>
      rw [hd] at hh
      exact False.elim (hi hh.symm)
    | succ n =>
      rw [hd] at hh
      obtain ⟨j,hj,hE⟩ := hh
      exact ⟨j,hE,(Nat.find_min' (h j) hj).trans_lt (Nat.lt_succ_self n)⟩
  let P : I → I := fun i => if he : i = root then i else (H i he).choose
  refine ⟨⟨d,P,h₀,?_,?_⟩⟩
  · intro i hi
    rw [show P i = (H i hi).choose by simp [P,hi]]
    exact (H i hi).choose_spec.1
  · intro i hi
    rw [show P i = (H i hi).choose by simp [P,hi]]
    exact (H i hi).choose_spec.2
end
end SingleCopyGisin.Svetlichny.PrivateFourParty
