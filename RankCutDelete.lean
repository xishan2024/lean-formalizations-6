module

public import RankConditionCut

@[expose] public section

namespace SingleCopyGisin
open scoped BigOperators
variable {I : Type} [Fintype I] [DecidableEq I]
variable {X A : I → Type} [∀ i, Fintype (A i)]

def flipCut (c : Cut I) : Cut I :=
  ⟨c.valᶜ, Finset.nonempty_iff_ne_empty.mpr (by simpa using c.property.2),
    by simpa using c.property.1.ne_empty⟩

def castCutBox {S T : Finset I} (h : S = T)
    (q : Box (fun j : S => X j.val) (fun j : S => A j.val)) :
    Box (fun j : T => X j.val) (fun j : T => A j.val) := h ▸ q

private theorem castCutBox_prob {S T : Finset I} (h : S = T)
    (q : Box (fun j : S => X j.val) (fun j : S => A j.val))
    (x : Config X) (a : Config A) :
    (castCutBox h q).prob (restrict T x) (restrict T a) = q.prob (restrict S x) (restrict S a) := by
  subst T
  rfl

def Component.flip {c : Cut I} (q : Component X A c) : Component X A (flipCut c) :=
  ⟨q.right,castCutBox (compl_compl c.val).symm q.left⟩

theorem Component.flip_prob {c : Cut I} (q : Component X A c) (x : Config X) (a : Config A) :
    q.flip.prob x a = q.prob x a := by
  unfold Component.prob Component.flip
  erw [castCutBox_prob,mul_comm]
  rfl

private def remainingEqRight (S : Finset I) (i : I) (hi : i ∈ S)
    (hsolo : ∀ j ∈ S, j = i) :
    Apart i ≃ (↑(Sᶜ : Finset I) : Type) where
  toFun j := ⟨j.val,Finset.mem_compl.mpr (fun hm => j.property (hsolo j.val hm))⟩
  invFun j := ⟨j.val,fun h => Finset.mem_compl.mp j.property (h.symm ▸ hi)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem conditioned_component_left_singleton (c : Cut I) (q : Component X A c)
    (i : I) (hi : i ∈ c.val) (hsolo : ∀ j ∈ c.val, j = i)
    (u : X i) (b : A i) (xRef : Config (fun j : Apart i => X j.val))
    (aRef : Config (fun j : Apart i => A j.val)) :
    ∃ (w : ℝ) (r : Box (fun j : Apart i => X j.val) (fun j : Apart i => A j.val)),
      0 ≤ w ∧ ∀ x a, q.prob (joinAt i u x) (joinAt i b a) = w * r.prob x a := by
  let e := remainingEqRight c.val i hi hsolo
  let r := q.right.reindexParties e
  let w := q.left.prob (restrict c.val (joinAt i u xRef)) (restrict c.val (joinAt i b aRef))
  refine ⟨w,r,q.left.nonneg _ _,fun x a => ?_⟩
  have H (D : I → Type) (v : D i) (f g : Config (fun j : Apart i => D j.val)) :
      restrict c.val (joinAt i v f) = restrict c.val (joinAt i v g) := by
    funext j
    have hji := hsolo j.val j.property
    change joinAt i v f j.val = joinAt i v g j.val
    rw [hji,joinAt_self,joinAt_self]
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

theorem conditioned_component_cases (c : Cut I) (q : Component X A c)
    (i : I) (u : X i) (b : A i) (xRef : Config (fun j : Apart i => X j.val))
    (aRef : Config (fun j : Apart i => A j.val)) :
    (∀ x a, q.prob (joinAt i u x) (joinAt i b a) = 0) ∨
    (∃ (c' : Cut (Apart i))
        (r : Component (fun j : Apart i => X j.val) (fun j : Apart i => A j.val) c')
        (w : ℝ),
      0 < w ∧ ∀ x a, q.prob (joinAt i u x) (joinAt i b a) = w * r.prob x a) ∨
    ((c.val = {i} ∨ c.valᶜ = {i}) ∧
      ∃ (w : ℝ) (r : Box (fun j : Apart i => X j.val) (fun j : Apart i => A j.val)),
        0 ≤ w ∧ ∀ x a, q.prob (joinAt i u x) (joinAt i b a) = w * r.prob x a) := by
  classical
  have H (c : Cut I) (q : Component X A c) (hi : i ∈ c.val) :
      (∀ x a, q.prob (joinAt i u x) (joinAt i b a) = 0) ∨
      (∃ (c' : Cut (Apart i))
          (r : Component (fun j : Apart i => X j.val) (fun j : Apart i => A j.val) c')
          (w : ℝ),
        0 < w ∧ ∀ x a, q.prob (joinAt i u x) (joinAt i b a) = w * r.prob x a) ∨
      (c.val = {i} ∧
        ∃ (w : ℝ) (r : Box (fun j : Apart i => X j.val) (fun j : Apart i => A j.val)),
          0 ≤ w ∧ ∀ x a, q.prob (joinAt i u x) (joinAt i b a) = w * r.prob x a) := by
    by_cases hL : ∃ j ∈ c.val, j ≠ i
    · let xRet : Config (fun j : Apart (⟨i,hi⟩ : c.val) => X j.val.val) :=
        fun j => xRef ⟨j.val.val,fun h => j.property (Subtype.ext h)⟩
      rcases conditioned_component_left c q i hi hL u b xRet with ⟨_,h0⟩ | ⟨r,hp,he⟩
      · exact Or.inl h0
      · exact Or.inr (Or.inl ⟨_,r,_,hp,he⟩)
    · push_neg at hL
      have hC : c.val = {i} := by
        ext j
        simp only [Finset.mem_singleton]
        exact ⟨hL j,fun h => h.symm ▸ hi⟩
      exact Or.inr (Or.inr ⟨hC,conditioned_component_left_singleton c q i hi hL u b xRef aRef⟩)
  by_cases hi : i ∈ c.val
  · rcases H c q hi with h0 | hg | ⟨hs,hbad⟩
    · exact Or.inl h0
    · exact Or.inr (Or.inl hg)
    · exact Or.inr (Or.inr ⟨Or.inl hs,hbad⟩)
  · rcases H (flipCut c) q.flip (Finset.mem_compl.mpr hi) with h0 | hg | ⟨hs,hbad⟩
    · exact Or.inl (by simpa only [Component.flip_prob] using h0)
    · exact Or.inr (Or.inl (by simpa only [Component.flip_prob] using hg))
    · exact Or.inr (Or.inr ⟨Or.inr hs,by simpa only [Component.flip_prob] using hbad⟩)

end SingleCopyGisin
#print axioms SingleCopyGisin.conditioned_component_cases
