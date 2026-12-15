module

public import Conditioning

@[expose] public section

namespace SingleCopyGisin
open scoped BigOperators
noncomputable local instance (P : Prop) : Decidable P := Classical.propDecidable P

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {X A : I → Type} [∀ i, Fintype (A i)]

def reindexConfig (D : I → Type) (e : J ≃ I) :
    Config (fun j : J => D (e j)) ≃ Config D :=
  Equiv.piCongrLeft D e

def reindexSubset (e : J ≃ I) (S : Finset J) :
    (↑S : Type) ≃ (↑(S.map e.toEmbedding) : Type) :=
  ⟨fun x => ⟨e x, Finset.mem_map.mpr ⟨x,x.property,rfl⟩⟩,
   fun y => ⟨e.symm y, by obtain ⟨x,hx,h⟩ := Finset.mem_map.mp y.property
                          have H : e.symm y.val = x := e.symm_apply_eq.mpr h.symm
                          rwa [H]⟩,
   fun x => Subtype.ext (e.symm_apply_apply x),
   fun y => Subtype.ext (e.apply_symm_apply y)⟩

theorem restrict_reindex_eq_iff (D : I → Type) (e : J ≃ I) (S : Finset J)
    (x y : Config (fun j : J => D (e j))) :
    restrict (S.map e.toEmbedding) (reindexConfig D e x) =
      restrict (S.map e.toEmbedding) (reindexConfig D e y) ↔
      restrict S x = restrict S y := by
  constructor
  · intro h
    funext j
    have h' := congrFun h (reindexSubset e S j)
    change Equiv.piCongrLeft D e x (e j.val) = Equiv.piCongrLeft D e y (e j.val) at h'
    simpa only [restrict,Equiv.piCongrLeft_apply_apply] using h'
  · intro h
    funext j
    obtain ⟨k,rfl⟩ := (reindexSubset e S).surjective j
    change Equiv.piCongrLeft D e x (e k.val) = Equiv.piCongrLeft D e y (e k.val)
    simpa only [restrict,Equiv.piCongrLeft_apply_apply] using congrFun h k

theorem reindex_box_marginal (q : Box X A) (e : J ≃ I)
    (S : Finset J) (x : Config (fun j : J => X (e j))) (b : (j : S) → A (e j)) :
    (∑ a : Config (fun j : J => A (e j)), if restrict S a = b then
      q.prob (reindexConfig X e x) (reindexConfig A e a) else 0) =
    ∑ a : Config A, if restrict (S.map e.toEmbedding) a =
      Equiv.piCongrLeft (fun j : (↑(S.map e.toEmbedding) : Type) => A j.val) (reindexSubset e S) b
        then q.prob (reindexConfig X e x) a else 0 := by
  classical
  rw [← (reindexConfig A e).sum_comp]
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  apply propext
  let R := Equiv.piCongrLeft (fun j : (↑(S.map e.toEmbedding) : Type) => A j.val) (reindexSubset e S)
  have ha : restrict (S.map e.toEmbedding) (reindexConfig A e a) = R (restrict S a) := by
    funext j
    obtain ⟨k,rfl⟩ := (reindexSubset e S).surjective j
    exact (Equiv.piCongrLeft_apply_apply A e a k.val).trans
      (Equiv.piCongrLeft_apply_apply (fun j : (↑(S.map e.toEmbedding) : Type) => A j.val)
        (reindexSubset e S) (restrict S a) k).symm
  rw [ha]
  exact R.injective.eq_iff.symm

def Box.reindexParties (q : Box X A) (e : J ≃ I) :
    Box (fun j : J => X (e j)) (fun j : J => A (e j)) where
  prob x a := q.prob (reindexConfig X e x) (reindexConfig A e a)
  nonneg _ _ := q.nonneg _ _
  total x := (reindexConfig A e).sum_comp _ |>.trans (q.total _)
  noSignalling := by
    classical
    intro S x y b hxy
    rw [reindex_box_marginal,reindex_box_marginal]
    apply q.noSignalling
    exact (restrict_reindex_eq_iff X e S x y).mpr hxy

end SingleCopyGisin
#print axioms SingleCopyGisin.Box.reindexParties
