module

public import Mathlib.Combinatorics.Hall.Finite
public import SvetlichnyNet

@[expose] public section

namespace SingleCopyGisin.Svetlichny
open scoped BigOperators
noncomputable section

variable {X I : Type} {D : X → X → ℝ} {δ : ℝ}

def Spaced (D : X → X → ℝ) (δ : ℝ) (s : Finset X) :=
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → δ ≤ D x y

structure Packing (D : X → X → ℝ) (δ : ℝ) where
  points : Finset X
  nonempty : points.Nonempty
  spaced : Spaced D δ points
  largest : ∀ s, Spaced D δ s → s.card ≤ points.card

namespace Packing

theorem exists_of_finite [Fintype I] (x₀ : X) (f : X → I)
    (hf : ∀ x y, f x = f y → D x y < δ) : Nonempty (Packing D δ) := by
  classical
  have hb (s : Finset X) (h : Spaced D δ s) : s.card ≤ Fintype.card I := by
    have hi : Function.Injective (fun a : s => f a) := by
      intro a b he
      apply Subtype.ext
      exact by_contra fun hne => (h a a.property b b.property hne).not_gt (hf _ _ he)
    simpa using Fintype.card_le_of_injective _ hi
  let T := {n : ℕ | ∃ s, Spaced D δ s ∧ s.card = n}
  have ht : T.Finite := (Set.finite_Iic (Fintype.card I)).subset (by
    rintro _ ⟨s,hs,rfl⟩
    exact hb s hs)
  have h₁ : 1 ∈ T := ⟨{x₀},by simp [Spaced],by simp⟩
  obtain ⟨_,⟨s,hs,rfl⟩,hm⟩ := T.exists_max_image id ht ⟨1,h₁⟩
  exact ⟨⟨s,Finset.card_pos.mp (hm 1 h₁),hs,fun t ht => hm _ ⟨t,ht,rfl⟩⟩⟩

variable (P : Packing D δ)

theorem covers (hD : ∀ x y, D x y = D y x) (h₀ : ∀ x, D x x = 0) (hd : 0 < δ) (x : X) :
    ∃ i : P.points, D x i < δ := by
  classical
  by_contra! h
  have hn : x ∉ P.points := fun hx => (h ⟨x,hx⟩).not_gt ((h₀ x).trans_lt hd)
  have hs : Spaced D δ (insert x P.points) := by
    intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with rfl|ha <;> rcases Finset.mem_insert.mp hb with rfl|hb
    · exact (hab rfl).elim
    · exact h ⟨_,hb⟩
    · rw [hD]; exact h ⟨_,by assumption⟩
    exact P.spaced a ha b hb hab
  have hc := P.largest _ hs
  rw [Finset.card_insert_of_notMem hn] at hc
  omega

theorem permute (hD : ∀ x y, D x y = D y x) (h₀ : ∀ x, D x x = 0) (hd : 0 < δ)
    (f : X → X) (hf : ∀ x y, D (f x) (f y) = D x y) :
    ∃ e : Equiv.Perm P.points, ∀ i : P.points, D (f i) (e i) < δ := by
  classical
  let F := fun i : P.points => f i
  let t := fun i => Finset.univ.filter (fun j : P.points => D (F i) j < δ)
  have hinj : Function.Injective F := by
    intro i j h
    apply Subtype.ext
    by_contra hn
    have h' := P.spaced i i.property j j.property hn
    rw [← hf,show f i.val = f j.val from h,h₀] at h'
    exact hd.not_ge h'
  have hall (s : Finset P.points) : s.card ≤ (s.biUnion t).card := by
    let r := Finset.univ \ s.biUnion t
    let id' := fun j : P.points => j.val
    have hfar (i) (hi : i ∈ s) (j) (hj : j ∈ r) : δ ≤ D (F i) j :=
      le_of_not_gt fun h => (Finset.mem_sdiff.mp hj).2
        (Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_filter.mpr ⟨Finset.mem_univ j,h⟩⟩)
    have hdj : Disjoint (s.image F) (r.image id') := by
      rw [Finset.disjoint_left]
      intro x hx hy
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j,hj,h⟩ := Finset.mem_image.mp hy
      have hh := hfar i hi j hj
      rw [← h,h₀] at hh
      exact hd.not_ge hh
    have hp : Spaced D δ (s.image F ∪ r.image id') := by
      intro x hx y hy hn
      rcases Finset.mem_union.mp hx with hx|hx <;> rcases Finset.mem_union.mp hy with hy|hy <;>
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx <;>
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
      · unfold F
        rw [hf]
        exact P.spaced _ i.property _ j.property (fun e => hn (congrArg f e))
      · exact hfar i hi j hj
      · rw [hD]; exact hfar j hj i hi
      · exact P.spaced _ i.property _ j.property hn
    have hh := P.largest _ hp
    rw [Finset.card_union_of_disjoint hdj,Finset.card_image_of_injective _ hinj,
      Finset.card_image_of_injective _ (show Function.Injective id' from Subtype.val_injective)] at hh
    have hr : r.card + (s.biUnion t).card = P.points.card := by
      rw [show r = Finset.univ \ s.biUnion t from rfl,Finset.card_sdiff_add_card_eq_card
        (Finset.subset_univ _),Finset.card_univ,Fintype.card_coe]
    omega
  obtain ⟨g,hg,ht⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg),fun i =>
    (Finset.mem_filter.mp (ht i)).2⟩

end Packing
end
end SingleCopyGisin.Svetlichny
