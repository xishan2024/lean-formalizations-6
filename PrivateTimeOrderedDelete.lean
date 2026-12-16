module
public import PrivateTimeOrderedWord
public import RankConditionCut
public import RankNS2Condition

@[expose] public section
namespace SingleCopyGisin.TimeOrdered
open scoped BigOperators
variable {I : Type} [Fintype I] [DecidableEq I]
variable {X A : I → Type} [∀ i, Fintype (A i)]

/-- The preimage of an original cut in the systems still present. -/
abbrev GoodCut (i : I) := {c : Cut I // Proper (awayCut c.val i)}

def cutAfterDelete (i : I) (c : GoodCut i) : Cut (Apart i) :=
  ⟨awayCut c.val.val i,c.property⟩

theorem goodCut_iff_not_singleton (i : I) (c : Cut I) :
    Proper (awayCut c.val i) ↔ ¬ (c.val = {i} ∨ c.valᶜ = {i}) := by
  constructor
  · rintro ⟨hn,hp⟩ (hl|hr)
    · obtain ⟨j,hj⟩ := hn
      exact j.property (by simpa [hl] using (mem_awayCut _ _ _).mp hj)
    · apply hp
      apply Finset.eq_univ_of_forall
      intro j
      apply (mem_awayCut _ _ _).mpr
      by_contra hj
      exact j.property (by simpa [hr] using (Finset.mem_compl.mpr hj : j.val ∈ c.valᶜ))
  · intro hn
    by_cases hi : i ∈ c.val
    · apply awayCut_proper_of_left c i hi
      by_contra! h
      apply hn
      left
      ext j
      exact ⟨fun hj => Finset.mem_singleton.mpr (h j hj),fun hj => (Finset.mem_singleton.mp hj).symm ▸ hi⟩
    · have hN : (awayCut c.val i).Nonempty := by
        obtain ⟨j,hj⟩ := c.property.1
        exact ⟨⟨j,fun e => hi (e ▸ hj)⟩,(mem_awayCut _ _ _).mpr hj⟩
      refine ⟨hN,fun he => hn (Or.inr ?_)⟩
      ext j
      constructor
      · intro hj
        apply Finset.mem_singleton.mpr
        by_contra hj'
        exact (Finset.mem_compl.mp hj) ((mem_awayCut _ _ ⟨j,hj'⟩).mp (he ▸ Finset.mem_univ _))
      · intro hj
        exact Finset.mem_compl.mpr fun h => hi ((Finset.mem_singleton.mp hj) ▸ h)

def equivDeletedGroup (i : I) (s : Finset I) (hi : i ∈ s) :
    (↑(awayCut s i) : Type) ≃ Apart (⟨i,hi⟩ : s) where
  toFun x := ⟨⟨x.val.val,(mem_awayCut s i x.val).mp x.property⟩,fun E => x.val.property (congrArg Subtype.val E)⟩
  invFun y := ⟨⟨y.val.val,fun E => y.property (Subtype.ext E)⟩, by simp [y.val.property]⟩
  left_inv _ := rfl
  right_inv _ := rfl

def equivUndeletedGroup (i : I) (s : Finset I) (hi : i ∉ s) :
    (↑(awayCut s i) : Type) ≃ s where
  toFun x := ⟨x.val.val,(mem_awayCut s i x.val).mp x.property⟩
  invFun y := ⟨⟨y.val,fun E => hi (E ▸ y.property)⟩,by simp [y.property]⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem awayCut_compl (s : Finset I) (i : I) :
    awayCut sᶜ i = (awayCut s i)ᶜ := by
  ext j
  simp

private theorem restrict_joinAt_deleted (D : I → Type) (s : Finset I) (i : I) (hi : i ∈ s)
    (a : D i) (x : Config (fun j : Apart i => D j.val)) :
    restrict s (joinAt i a x) =
      joinAt (D := fun j : s => D j.val) ⟨i,hi⟩ a
        (reindexConfig (fun j : Apart (⟨i,hi⟩ : s) => D j.val.val) (equivDeletedGroup i s hi)
          (restrict (awayCut s i) x)) := by
  funext j
  have hh (r : Apart (⟨i,hi⟩ : s)) :
      reindexConfig (fun j : Apart (⟨i,hi⟩ : s) => D j.val.val) (equivDeletedGroup i s hi)
        (restrict (awayCut s i) x) r =
          x ⟨r.val.val,fun E => r.property (Subtype.ext E)⟩ := by
    obtain ⟨k,rfl⟩ := (equivDeletedGroup i s hi).surjective r
    erw [reindexConfig,Equiv.piCongrLeft_apply_apply]
    rfl
  by_cases hj : j.val = i
  · have h : j = ⟨i,hi⟩ := Subtype.ext hj
    subst j
    change joinAt i a x i = _
    rw [joinAt_self,joinAt_self]
  · change joinAt i a x j.val = _
    rw [joinAt_other (D := D) i a x ⟨j.val,hj⟩]
    rw [joinAt_other (D := fun j : s => D j.val) ⟨i,hi⟩ a _
      ⟨j,fun E => hj (congrArg Subtype.val E)⟩]
    exact (hh ⟨j,fun E => hj (congrArg Subtype.val E)⟩).symm

private theorem restrict_joinAt_undeleted (D : I → Type) (s : Finset I) (i : I) (hi : i ∉ s)
    (a : D i) (x : Config (fun j : Apart i => D j.val)) :
    restrict s (joinAt i a x) =
      reindexConfig (fun j : s => D j.val) (equivUndeletedGroup i s hi)
        (restrict (awayCut s i) x) := by
  funext j
  obtain ⟨k,rfl⟩ := (equivUndeletedGroup i s hi).surjective j
  erw [reindexConfig,Equiv.piCongrLeft_apply_apply]
  exact joinAt_other i a x k.val

noncomputable def canonicalOrderedBox {o : Order I} (a : Config A) : OrderedBox o X A :=
  OrderedBox.ofBox o (fixedOutputBox a)

/-- An order that measures the removed site first induces the declared order
on the rest. A zero-probability conditioned branch carries weight zero. -/
theorem ordered_box_condition_factor (s : Finset I) (i : I) (hi : i ∈ s)
    (o : Order (awayCut s i)) (u : X i) (b : A i)
    (xRef : Config (fun j : Apart i => X j.val)) (aRef : Config (fun j : Apart i => A j.val))
    (Q : OrderedBox (Order.prepend (⟨i,hi⟩ : s) (o.map (equivDeletedGroup i s hi)))
      (fun j : s => X j.val) (fun j : s => A j.val)) :
    ∃ (w : ℝ) (L : OrderedBox o (fun j : awayCut s i => X j.val.val)
      (fun j : awayCut s i => A j.val.val)),
      0 ≤ w ∧ ∀ x a, Q.prob (restrict s (joinAt i u x)) (restrict s (joinAt i b a)) =
        w * L.prob (restrict (awayCut s i) x) (restrict (awayCut s i) a) := by
  let j : s := ⟨i,hi⟩
  let e := equivDeletedGroup i s hi
  let t := o.map e
  let x₀ := reindexConfig (fun j : Apart j => X j.val.val) e (restrict (awayCut s i) xRef)
  let w := ∑ a, orderedSlice j t Q u b x₀ a
  have hw : 0 ≤ w := Finset.sum_nonneg fun _ _ => Q.nonneg _ _
  by_cases hp : 0 < w
  · let L := (conditionedOrderedBox j t Q u b x₀ hp).reindexParties e o
    refine ⟨w,L,hw,fun x a => ?_⟩
    rw [restrict_joinAt_deleted X s i hi,restrict_joinAt_deleted A s i hi]
    change _ = w * (_ / w)
    rw [← mul_div_assoc,mul_div_cancel_left₀ _ hp.ne']
    rfl
  · have hz : w = 0 := le_antisymm (le_of_not_gt hp) hw
    refine ⟨0,canonicalOrderedBox (restrict (awayCut s i) aRef),le_rfl,fun x a => ?_⟩
    rw [zero_mul,restrict_joinAt_deleted X s i hi,restrict_joinAt_deleted A s i hi]
    exact orderedSlice_zero_of_zero_total j t Q u b x₀ _ _ hz

/-- Reindexing an unconditioned cut factor leaves its local probabilities
unchanged at any original setting/outcome with the selected site inserted. -/
theorem ordered_box_undeleted_factor (s : Finset I) (i : I) (hi : i ∉ s)
    (o : Order (awayCut s i))
    (Q : OrderedBox (o.map (equivUndeletedGroup i s hi)) (fun j : s => X j.val) (fun j : s => A j.val))
    (u : X i) (b : A i) (x : Config (fun j : Apart i => X j.val)) (a : Config (fun j : Apart i => A j.val)) :
    Q.prob (restrict s (joinAt i u x)) (restrict s (joinAt i b a)) =
      (Q.reindexParties (equivUndeletedGroup i s hi) o).prob
        (restrict (awayCut s i) x) (restrict (awayCut s i) a) := by
  rw [restrict_joinAt_undeleted X s i hi,restrict_joinAt_undeleted A s i hi]
  rfl

#print axioms ordered_box_condition_factor

def groupEq (s t : Finset I) (h : s = t) : s ≃ t where
  toFun j := ⟨j.val,h ▸ j.property⟩
  invFun j := ⟨j.val,h.symm ▸ j.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem groupEq_reindex_restrict (D : I → Type) (s t : Finset I) (h : s = t) (x : Config D) :
    reindexConfig (fun j : t => D j.val) (groupEq s t h) (restrict s x) = restrict t x := by
  funext j
  obtain ⟨k,rfl⟩ := (groupEq s t h).surjective j
  erw [reindexConfig,Equiv.piCongrLeft_apply_apply]
  rfl

theorem orderedComp_total {c : Cut I} {o : LeftOrder c} {t : RightOrder c}
    (q : OrderedComponent c o t X A) (x : Config X) : ∑ a, q.prob x a = 1 := by
  classical
  let e := splitOutcome c.val A
  rw [← e.symm.sum_comp,Fintype.sum_prod_type]
  unfold OrderedComponent.prob
  have hl (u : ((j : c.val) → A j) × ((j : (c.valᶜ : Finset I)) → A j)) :
      restrict c.val (e.symm u) = u.1 := congrArg Prod.fst (e.apply_symm_apply u)
  have hr (u : ((j : c.val) → A j) × ((j : (c.valᶜ : Finset I)) → A j)) :
      restrict c.valᶜ (e.symm u) = u.2 := congrArg Prod.snd (e.apply_symm_apply u)
  simp_rw [hl,hr,← Finset.mul_sum,q.right.total,mul_one,q.left.total]

/-- The per-cut contribution among the remaining parties retains an ordered
product mixture for each pair of orders. The order used on the larger
experiment prepends the conditioned party in its group. -/
theorem OrderInvariantK2.conditioned_good_cut {P : Config X → Config A → ℝ}
    (M : OrderInvariantK2 P) (i : I) (c : GoodCut i) (u : X i) (b : A i)
    (xRef : Config (fun j : Apart i => X j.val)) (aRef : Config (fun j : Apart i => A j.val))
    (o : LeftOrder (cutAfterDelete i c)) (t : RightOrder (cutAfterDelete i c)) :
    ∃ D : OrderedCutDecomposition (cutAfterDelete i c) o t
        (fun x a => M.contribution c.val (joinAt i u x) (joinAt i b a)),
      (∑ k, D.weight k) = ∑ a, M.contribution c.val (joinAt i u xRef) (joinAt i b a) := by
  classical
  let C := c.val
  let C' := cutAfterDelete i c
  let ea := groupEq C'.valᶜ (awayCut C.valᶜ i) (awayCut_compl C.val i).symm
  suffices H : Nonempty (OrderedCutDecomposition C' o t
        (fun x a => M.contribution C (joinAt i u x) (joinAt i b a))) by
    obtain ⟨D⟩ := H
    refine ⟨D,?_⟩
    have he (a : Config (fun j : Apart i => A j.val)) :
        M.contribution C (joinAt i u xRef) (joinAt i b a) =
          ∑ k, D.weight k * (D.component k).prob xRef a := D.represents xRef a
    change (∑ k, D.weight k) =
      ∑ a, M.contribution C (joinAt i u xRef) (joinAt i b a)
    simp_rw [he]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum,orderedComp_total,mul_one]
  by_cases hi : i ∈ C.val
  · have hi' : i ∉ (C.valᶜ : Finset I) := fun h => Finset.mem_compl.mp h hi
    let Q := M.ordered C (Order.prepend (⟨i,hi⟩ : C.val) (o.map (equivDeletedGroup i C.val hi)))
      ((t.map ea).map (equivUndeletedGroup i C.valᶜ hi'))
    have H (k : Fin Q.count) := ordered_box_condition_factor C.val i hi o u b xRef aRef
      (Q.component k).left
    choose w L hw hL using H
    let R (k : Fin Q.count) :=
      (((Q.component k).right.reindexParties (equivUndeletedGroup i C.valᶜ hi') (t.map ea)).reindexParties ea t)
    let M' (k : Fin Q.count) : OrderedComponent C' o t
      (fun j : Apart i => X j.val) (fun j : Apart i => A j.val) := ⟨L k,R k⟩
    refine ⟨⟨Q.count,fun k => Q.weight k * w k,fun k => mul_nonneg (Q.weight_nonneg k) (hw k),M',?_⟩⟩
    intro x a
    rw [Q.represents]
    apply Finset.sum_congr rfl
    intro k _
    have hr := ordered_box_undeleted_factor C.valᶜ i hi' (t.map ea) (Q.component k).right u b x a
    unfold OrderedComponent.prob
    rw [hL,hr]
    simp only [M',R,OrderedBox.reindexParties]
    have hx := groupEq_reindex_restrict (fun j : Apart i => X j.val) C'.valᶜ
      (awayCut C.valᶜ i) (awayCut_compl C.val i).symm x
    have ha := groupEq_reindex_restrict (fun j : Apart i => A j.val) C'.valᶜ
      (awayCut C.valᶜ i) (awayCut_compl C.val i).symm a
    change reindexConfig (fun j : awayCut C.valᶜ i => X j.val.val) ea (restrict C'.valᶜ x) = _ at hx
    change reindexConfig (fun j : awayCut C.valᶜ i => A j.val.val) ea (restrict C'.valᶜ a) = _ at ha
    erw [hx,ha]
    dsimp only [C',cutAfterDelete,C] 
    ring
  · have hi' : i ∈ (C.valᶜ : Finset I) := Finset.mem_compl.mpr hi
    let Q := M.ordered C (o.map (equivUndeletedGroup i C.val hi))
      (Order.prepend (⟨i,hi'⟩ : (C.valᶜ : Finset I)) ((t.map ea).map (equivDeletedGroup i C.valᶜ hi')))
    have H (k : Fin Q.count) := ordered_box_condition_factor C.valᶜ i hi' (t.map ea) u b xRef aRef
      (Q.component k).right
    choose w R hw hR using H
    let L (k : Fin Q.count) := (Q.component k).left.reindexParties (equivUndeletedGroup i C.val hi) o
    let M' (k : Fin Q.count) : OrderedComponent C' o t
      (fun j : Apart i => X j.val) (fun j : Apart i => A j.val) := ⟨L k,(R k).reindexParties ea t⟩
    refine ⟨⟨Q.count,fun k => Q.weight k * w k,fun k => mul_nonneg (Q.weight_nonneg k) (hw k),M',?_⟩⟩
    intro x a
    rw [Q.represents]
    apply Finset.sum_congr rfl
    intro k _
    have hl := ordered_box_undeleted_factor C.val i hi o (Q.component k).left u b x a
    unfold OrderedComponent.prob
    rw [hR,hl]
    simp only [M',L,OrderedBox.reindexParties]
    have hx := groupEq_reindex_restrict (fun j : Apart i => X j.val) C'.valᶜ
      (awayCut C.valᶜ i) (awayCut_compl C.val i).symm x
    have ha := groupEq_reindex_restrict (fun j : Apart i => A j.val) C'.valᶜ
      (awayCut C.valᶜ i) (awayCut_compl C.val i).symm a
    change reindexConfig (fun j : awayCut C.valᶜ i => X j.val.val) ea (restrict C'.valᶜ x) = _ at hx
    change reindexConfig (fun j : awayCut C.valᶜ i => A j.val.val) ea (restrict C'.valᶜ a) = _ at ha
    erw [hx,ha]
    dsimp only [C',cutAfterDelete,C] 
    ring

#print axioms OrderInvariantK2.conditioned_good_cut
end SingleCopyGisin.TimeOrdered
