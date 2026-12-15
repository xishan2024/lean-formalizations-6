module

public import RankActualEq13
public import LocalMenus

@[expose] public section

namespace SingleCopyGisin
open scoped BigOperators
variable {n m : ℕ} {d : Fin n → ℕ}

theorem physical_eq13_finite_test
    (ψ : PureState d) (i : Fin n) (e : Fin m ≃ Apart i)
    (U V : Basis (d i)) (a b : Fin (d i))
    (hn : tensorInner (physicalRestAmp ψ i e U a) (physicalRestAmp ψ i e U a) ≠ 0) :
    ∃ (T : LocalProjectiveTree (dimensionsInOrder (reindexDims e d))),
      ∀ {L : Type} [Fintype L] (w : L → ℝ) (_ : ∀ l, 0 ≤ w l)
        (E F : L → Prop) [DecidablePred E] [DecidablePred F]
        (B : L → Box (fun j : Fin m => Basis (d (e j).val)) (fun j => Fin (d (e j).val))),
        let D := reindexDims e d
        let x := fun l => rankBasisConfig D (T.freeze l)
        let z := fun l => (rankWordEquiv D).symm l
        let p := fun l => born ψ
          (joinAt i U (reindexConfig (fun j : Apart i => Basis (d j.val)) e (x l)))
          (joinAt i a (restWordEquiv e d (z l)))
        let q := fun l => born ψ
          (joinAt i V (reindexConfig (fun j : Apart i => Basis (d j.val)) e (x l)))
          (joinAt i b (restWordEquiv e d (z l)))
        (∀ l, (∑ j, if E j then w j * (B j).prob (x l) (z l) else 0) ≤ p l) →
        (∀ l, (∑ j, if F j then w j * (B j).prob (x l) (z l) else 0) ≤ q l) →
        let s := physicalRestAmp ψ i e U a
        let y := physicalRestAmp ψ i e V b
        (∑ j, if E j ∧ F j then w j else 0) ≤
          ‖tensorInner s y / tensorInner s s‖^2 * ∑ z, ‖s z‖^2 := by
  obtain ⟨T,tag,hT⟩ := exist_original_crossed_tests ψ i e U V a b hn
  refine ⟨T,?_⟩
  intro L inst w hw E F dE dF B D x z p q hp hq s y
  dsimp only at hT
  change (∑ l, if tag l then p l else 0) = 0 ∧
    (∑ l, if tag l then 0 else q l) = ‖tensorInner s y / tensorInner s s‖^2 * ∑ z, ‖s z‖^2 at hT
  have H := singleton_overlap_from_finite_frozen_leaves (L := L) T tag E F w hw
    (fun j S o => (B j).prob (rankBasisConfig D S) ((rankWordEquiv D).symm o))
    (fun j => rankWord_prefix_of_box D (B j)) (fun j _ _ => (B j).nonneg _ _) p q hp hq
  rwa [hT.1,hT.2,zero_add] at H

noncomputable def Box.extendBasisMenu {k : ℕ} {A : Fin k → Type} [∀ i, Fintype (A i)]
    {D : Fin k → ℕ} (S : (i : Fin k) → Finset (Basis (D i)))
    (default : ∀ i, {v : Basis (D i) // v ∈ S i})
    (B : Box (fun i => {v : Basis (D i) // v ∈ S i}) A) :
    Box (fun i => Basis (D i)) A := by
  classical
  exact B.pullbackMenu (fun i u => if h : u ∈ S i then ⟨u,h⟩ else default i)

theorem Box.extendBasisMenu_eq {k : ℕ} {A : Fin k → Type} [∀ i, Fintype (A i)]
    {D : Fin k → ℕ} (S : (i : Fin k) → Finset (Basis (D i)))
    (default : ∀ i, {v : Basis (D i) // v ∈ S i})
    (B : Box (fun i => {v : Basis (D i) // v ∈ S i}) A)
    (u : ∀ i, {v : Basis (D i) // v ∈ S i}) (a : Config A) :
    (B.extendBasisMenu S default).prob (fun i => (u i).val) a = B.prob u a := by
  classical
  have H : (fun i => if h : (u i).val ∈ S i then ⟨(u i).val,h⟩ else default i) = u := by
    funext i
    simp [(u i).property]
  exact congrArg (fun v => B.prob v a) H

end SingleCopyGisin
#print axioms SingleCopyGisin.physical_eq13_finite_test
#print axioms SingleCopyGisin.Box.extendBasisMenu_eq
