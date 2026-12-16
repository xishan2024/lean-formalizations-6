module
public import PrivateTimeOrderedSingleton
public import PrivateTimeOrderedWord
public import PrivateTimeOrderedMenu
public import RankEq13Assembly

@[expose] public section
namespace SingleCopyGisin.TimeOrdered
open scoped BigOperators
open HighRank
variable {n m : ℕ} {d : Fin n → ℕ}

theorem physical_eq13_ordered_finite_test
    (ψ : PureState d) (i : Fin n) (e : Fin m ≃ Apart i)
    (U V : Basis (d i)) (a b : Fin (d i))
    (hn : tensorInner (physicalRestAmp ψ i e U a) (physicalRestAmp ψ i e U a) ≠ 0) :
    ∃ (T : LocalProjectiveTree (dimensionsInOrder (reindexDims e d))),
      ∀ {L : Type} [Fintype L] (w : L → ℝ) (_ : ∀ l, 0 ≤ w l)
        (E F : L → Prop) [DecidablePred E] [DecidablePred F]
        (B : L → OrderedBox (finObserverOrder m) (fun j : Fin m => Basis (d (e j).val)) (fun j => Fin (d (e j).val))),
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
    (fun j => rankWord_prefix_of_ordered_box D (B j)) (fun j _ _ => (B j).nonneg _ _) p q hp hq
  rwa [hT.1,hT.2,zero_add] at H

private theorem wm_le_slices {I L : Type} [Fintype L] (w : L → ℝ)
    {X A : I → Type} [Fintype I] [DecidableEq I] [∀ j, Fintype (A j)]
    {restOrder : Order I} (Q : L → OrderedBox restOrder X A) (x : Config X)
    (E : L → Prop) [DecidablePred E] (v : ℝ)
    (h : ∀ a, (∑ l, if E l then w l * (Q l).prob x a else 0) ≤ v) :
    wm w E ≤ Fintype.card (Config A) * v := by
  classical
  have H : (∑ a : Config A, ∑ l, if E l then w l * (Q l).prob x a else 0) ≤
      ∑ _ : Config A, v := Finset.sum_le_sum (fun a _ => h a)
  rw [Finset.sum_comm,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at H
  convert H using 1
  · unfold wm
    apply Finset.sum_congr rfl
    intro l _
    by_cases hl : E l
    · simp only [hl,if_true,← Finset.mul_sum,(Q l).total,mul_one]
    · simp [hl]

theorem exists_ordered_common_menu_small_singleton
    (ψ : PureState d) (hno : ¬ HasFiniteOrderInvariantK2Witness ψ)
    (i : Fin n) (e : Fin m ≃ Apart i)
    (pref : ∀ j, Finset (Basis (d j))) (default : ∀ j, {v : Basis (d j) // v ∈ pref j})
    (aRef : RWord d i)
    (U : Basis (d i)) (a : Fin (d i)) (hu : U ∈ pref i)
    (T : Finset (OverlapTest (d i))) (ε : ℝ)
    (hTests : ∀ {L : Type} [Fintype L] (w : L → ℝ) (_ : ∀ l, 0 ≤ w l)
      (A : L → Basis (d i) → Fin (d i)),
      (∀ t ∈ T, wm w (fun l => A l t.1.1 = t.1.2 ∧ A l t.2.1 = t.2.2) ≤
        ‖contractionInner ψ i t.1.ray t.2.ray‖^2 /
          contractionWeight ψ i (fun j => star (t.1.ray j))) →
      wm w (fun l => A l U = a) ≤ ε) :
    ∃ (S : ∀ j, Finset (Basis (d j))) (_ : ∀ j, pref j ⊆ S j)
       (u : {v : Basis (d i) // v ∈ S i}) (_ : u.val = U)
       (xRef : Config (fun j : Apart i => {v : Basis (d j.val) // v ∈ S j.val}))
       (M : OrderInvariantK2 (fun (x : Config (fun j => {v : Basis (d j) // v ∈ S j})) (a : Word d) =>
        born ψ (fun j => (x j).val) a)),
        (∑ b, singletonCutWeight M i u a xRef b) ≤ ε := by
  classical
  let D := reindexDims e d
  let WordL := LocalWord (dimensionsInOrder D)
  let mass (t : OverlapTest (d i)) := contractionWeight ψ i (fun k => star (t.1.ray k))
  let J := {t : OverlapTest (d i) // t ∈ T ∧ 0 < mass t}
  let fJ (j : J) : (↑T : Type) := ⟨j.val,j.property.1⟩
  letI : Finite J := Finite.of_injective fJ (by
    intro a b h
    apply Subtype.ext
    exact congrArg (fun z : (↑T : Type) => z.val) h)
  letI : Fintype J := Fintype.ofFinite _
  have st (t : J) := physical_eq13_ordered_finite_test ψ i e t.val.1.1 t.val.2.1 t.val.1.2 t.val.2.2
    (by
      rw [tensorInner_self,physicalRest_mass]
      exact Complex.ofReal_ne_zero.mpr t.property.2.ne')
  choose tree cert using st
  let placement (V : Basis (d i)) (x : Config (fun j : Apart i => Basis (d j.val))) :=
    joinAt (D := fun j => Basis (d j)) i V x
  let xc (t : J) (l : WordL) := rankBasisConfig D ((tree t).freeze l)
  let xr (t : J) (l : WordL) :=
    reindexConfig (fun j : Apart i => Basis (d j.val)) e (xc t l)
  let ref : Config (fun j : Apart i => Basis (d j.val)) := fun j => (default j.val).val
  let full (t : J) (l : WordL) := placement t.val.1.1 (xr t l)
  let S (j : Fin n) : Finset (Basis (d j)) :=
    ((pref j ∪ T.image (fun t => placement t.1.1 ref j)) ∪
      T.image (fun t => placement t.2.1 ref j)) ∪
       (Finset.univ : Finset (J × WordL)).image (fun z => full z.1 z.2 j)
  have hpref (j : Fin n) : pref j ⊆ S j := by
    intro v hv
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hv))
  have hleft (t : OverlapTest (d i)) (ht : t ∈ T) : t.1.1 ∈ S i := by
    have H := Finset.mem_union_left
      ((Finset.univ : Finset (J × WordL)).image (fun z => full z.1 z.2 i))
      (Finset.mem_union_left (T.image (fun t => placement t.2.1 ref i))
        (Finset.mem_union_right (pref i) (Finset.mem_image_of_mem (fun t => placement t.1.1 ref i) ht)))
    simpa only [S,placement,joinAt_self] using H
  have hright (t : OverlapTest (d i)) (ht : t ∈ T) : t.2.1 ∈ S i := by
    have H := Finset.mem_union_left
      ((Finset.univ : Finset (J × WordL)).image (fun z => full z.1 z.2 i))
      (Finset.mem_union_right (pref i ∪ T.image (fun t => placement t.1.1 ref i))
        (Finset.mem_image_of_mem (fun t => placement t.2.1 ref i) ht))
    simpa only [S,placement,joinAt_self] using H
  have hrest (t : J) (l : WordL) (j : Apart i) : xr t l j ∈ S j.val := by
    have H := Finset.mem_union_right
      ((pref j.val ∪ T.image (fun t => placement t.1.1 ref j.val)) ∪
        T.image (fun t => placement t.2.1 ref j.val))
      (Finset.mem_image_of_mem (fun z : J × WordL => full z.1 z.2 j.val) (Finset.mem_univ (t,l)))
    simpa only [S,full,placement,joinAt_other] using H
  let X (j : Fin n) := {b : Basis (d j) // b ∈ S j}
  let defx (j : Fin n) : X j := ⟨(default j).val,hpref j (default j).property⟩
  let chooseBasis (j : Fin n) (V : Basis (d j)) : X j :=
    if h : V ∈ S j then ⟨V,h⟩ else defx j
  have rel (j : Fin n) (V : Basis (d j)) (h : V ∈ S j) : (chooseBasis j V).val = V := by
    simp [chooseBasis,h]
  let u := chooseBasis i U
  let xRef : Config (fun j : Apart i => X j.val) := fun j => defx j.val
  obtain ⟨M⟩ := ordered_for_finite_basis_menu_of_no_witness ψ hno S (fun j => ⟨_,(defx j).property⟩)
  let restOrder := (finObserverOrder m).map e
  obtain ⟨L,instL,w,D₀,R,hw,hR⟩ := M.singleton_deterministic_response i restOrder xRef aRef
  letI := instL
  let A (l : L) (V : Basis (d i)) := D₀ l (chooseBasis i V)
  have Dom (u : X i) (b : Fin (d i)) (x : Config (fun j : Apart i => X j.val)) (a : RWord d i) :
      (∑ z, if D₀ z u = b then w z * (R z).prob x a else 0) ≤
        born ψ (fun j => (joinAt i u x j).val) (joinAt i b a) := by
    rw [hR]
    exact singletonCutWeight_le M i u b x a
  have place_eq (v : X i) (x : Config (fun j : Apart i => X j.val)) :
      (fun j => (joinAt i v x j).val) = placement v.val (fun j => (x j).val) := by
    funext j
    by_cases h : j = i
    · subst j; simp [placement]
    · exact congrArg (fun b : X j => b.val) (joinAt_other i v x ⟨j,h⟩) |>.trans
        ((joinAt_other (D := fun j => Basis (d j)) i v.val (fun j => (x j).val) ⟨j,h⟩).symm)
  have HB (t : OverlapTest (d i)) (ht : t ∈ T) :
      wm w (fun l => A l t.1.1 = t.1.2 ∧ A l t.2.1 = t.2.2) ≤
        ‖contractionInner ψ i t.1.ray t.2.ray‖^2 / mass t := by
    have h0 : 0 ≤ mass t := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    by_cases hm : 0 < mass t
    · let j : J := ⟨t,ht,hm⟩
      let B (l : L) : OrderedBox (finObserverOrder m) (fun q : Fin m => Basis (D q))
          (fun q => Fin (D q)) :=
        ((R l).reindexParties e (finObserverOrder m)).pullbackMenu (fun q v => chooseBasis (e q).val v)
      have hdom (V : Basis (d i)) (b : Fin (d i)) (hV : V ∈ S i) (l : WordL) :
          (∑ z, if A z V = b then w z *
            (B z).prob (xc j l) ((rankWordEquiv D).symm l) else 0) ≤
          born ψ (placement V (xr j l)) (joinAt i b (restWordEquiv e d ((rankWordEquiv D).symm l))) := by
        let XX := reindexConfig (fun q : Apart i => X q.val) e
          (fun q => chooseBasis (e q).val (xc j l q))
        have Hx (q : Apart i) : (XX q).val = xr j l q := by
          obtain ⟨r,rfl⟩ := e.surjective q
          simp only [XX,xr,reindexConfig,Equiv.piCongrLeft_apply_apply]
          apply rel
          simpa only [xr,reindexConfig,Equiv.piCongrLeft_apply_apply] using hrest j l (e r)
        have Dm := Dom (chooseBasis i V) b XX (restWordEquiv e d ((rankWordEquiv D).symm l))
        rw [place_eq, rel i V hV, funext Hx] at Dm
        exact Dm
      have H := cert j w hw (fun l => A l t.1.1 = t.1.2)
        (fun l => A l t.2.1 = t.2.2) B
        (hdom t.1.1 t.1.2 (hleft t ht)) (hdom t.2.1 t.2.2 (hright t ht))
      dsimp only at H
      rw [tensorInner_self (physicalRestAmp ψ i e t.1.1 t.1.2),
        physicalRest_mass,physicalRest_inner] at H
      change _ ≤ ‖contractionInner ψ i t.1.ray t.2.ray / (mass t : ℂ)‖^2 * mass t at H
      simp only [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hm,div_pow] at H
      have hEq : (‖contractionInner ψ i t.1.ray t.2.ray‖^2 / mass t^2)*mass t =
          ‖contractionInner ψ i t.1.ray t.2.ray‖^2 / mass t := by
        field_simp [hm.ne'] <;> ring
      rw [hEq] at H
      unfold wm
      convert H using 1
      apply Finset.sum_congr rfl
      intro z _
      by_cases hh : A z t.1.1 = t.1.2 ∧ A z t.2.1 = t.2.2 <;> simp [hh]
    · have hz := le_antisymm (le_of_not_gt hm) h0
      have hSuper : wm w (fun l => A l t.1.1 = t.1.2) ≤ 0 := by
        have H := wm_le_slices w R xRef (fun l => A l t.1.1 = t.1.2) 0 (fun a => by
          have Dm := Dom (chooseBasis i t.1.1) t.1.2 xRef a
          rw [place_eq,rel _ _ (hleft t ht),born_slice_zero_of_mass_zero ψ i t.1.1 t.1.2 _ _ hz] at Dm
          exact Dm)
        simpa using H
      simpa [hz] using (wm_mono w hw (fun _ h => h.1)).trans hSuper
  refine ⟨S,hpref,u,rel _ _ (hpref _ hu),xRef,M,?_⟩
  have he : (∑ b, singletonCutWeight M i u a xRef b) = wm w (fun l => A l U = a) := by
    simp_rw [← hR]
    rw [Finset.sum_comm]
    unfold wm
    apply Finset.sum_congr rfl
    intro l _
    by_cases h : D₀ l u = a <;> simp [h,A,u,← Finset.mul_sum,(R l).total]
  rw [he]
  exact hTests w hw A HB


#print axioms exists_ordered_common_menu_small_singleton
end SingleCopyGisin.TimeOrdered
