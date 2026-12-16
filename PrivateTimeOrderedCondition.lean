module
public import PrivateTimeOrderedModel
public import Conditioning

@[expose] public section
namespace SingleCopyGisin.TimeOrdered
open scoped BigOperators
variable {I : Type} [Fintype I] [DecidableEq I]
variable {X A : I → Type} [∀ i, Fintype (A i)]

def Order.prepend (i : I) (o : Order (Apart i)) : Order I where
  observers := i :: o.observers.map Subtype.val
  nodup := by
    refine List.nodup_cons.mpr ⟨?_, o.nodup.map Subtype.val_injective⟩
    simp only [List.mem_map, not_exists]
    rintro j ⟨_,h⟩
    exact j.property h
  complete j := by
    by_cases h : j = i
    · exact List.mem_cons.mpr (Or.inl h)
    · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨j,h⟩, o.complete _, rfl⟩)

theorem Order.prepend_prefix (i : I) (o : Order (Apart i)) (k : ℕ) :
    (Order.prepend i o).prefix (k+1) = supportWith i (o.prefix k) := by
  change ((i :: o.observers.map Subtype.val).take (k+1)).toFinset =
    insert i ((o.observers.take k).toFinset.map ⟨Subtype.val,Subtype.val_injective⟩)
  rw [List.take_succ_cons, ← List.map_take]
  ext j
  simp only [Finset.mem_insert, List.mem_toFinset, List.mem_cons, List.mem_map, Finset.mem_map, Function.Embedding.coeFn_mk]

def orderedSlice (i : I) (o : Order (Apart i))
    (q : OrderedBox (Order.prepend i o) X A) (u : X i) (v : A i)
    (x : Config (fun j : Apart i => X j.val)) (a : Config (fun j : Apart i => A j.val)) : ℝ :=
  q.prob (joinAt i u x) (joinAt i v a)

theorem orderedSlice_causal (i : I) (o : Order (Apart i))
    (q : OrderedBox (Order.prepend i o) X A) (u : X i) (v : A i) :
    PrefixCausal o (orderedSlice i o q u v) := by
  classical
  intro k x y b hxy
  let S := o.prefix k
  have hL : restrict (supportWith i S) (joinAt i u x) =
      joinSelected i S u (restrict S y) := by
    apply (restrict_supportWith_iff i S u _ (restrict S y)).mpr
    refine ⟨joinAt_self _ _ _, ?_⟩
    simpa only [joinAt_other] using hxy
  have hR : restrict (supportWith i S) (joinAt i u y) = joinSelected i S u (restrict S y) :=
    (restrict_supportWith_iff i S u _ (restrict S y)).mpr
      ⟨joinAt_self _ _ _, by simp only [joinAt_other]⟩
  have h (E : Finset I) (he : (Order.prepend i o).prefix (k+1) = E)
      (z : (j : E) → A j) (hx : restrict E (joinAt i u x) = restrict E (joinAt i u y)) :
      marg E q.prob (joinAt i u x) z = marg E q.prob (joinAt i u y) z := by
    subst E
    exact q.causal (k+1) _ _ _ hx
  have he := h (supportWith i S) (Order.prepend_prefix i o k) (joinSelected i S v b)
    (hL.trans hR.symm)
  unfold marg at he ⊢
  simp_rw [restrict_supportWith_iff] at he
  rw [sum_singleton_slice i v (q.prob (joinAt i u x)) (fun t => restrict S t = b),
      sum_singleton_slice i v (q.prob (joinAt i u y)) (fun t => restrict S t = b)] at he
  exact he

theorem orderedSlice_total_eq (i : I) (o : Order (Apart i))
    (q : OrderedBox (Order.prepend i o) X A) (u : X i) (v : A i)
    (x y : Config (fun j : Apart i => X j.val)) :
    (∑ a, orderedSlice i o q u v x a) = ∑ a, orderedSlice i o q u v y a := by
  classical
  have hS : o.prefix 0 = ∅ := by simp [Order.prefix]
  have H (S : Finset (Apart i)) (hS : o.prefix 0 = S)
      (b : (j : S) → A j.val) (hh : restrict S x = restrict S y) :
      marg S (orderedSlice i o q u v) x b = marg S (orderedSlice i o q u v) y b := by
    subst S
    exact orderedSlice_causal i o q u v 0 x y b hh
  let b : (j : (∅ : Finset (Apart i))) → A j.val :=
    fun j => (Finset.notMem_empty _ j.property).elim
  have hab (a : Config (fun j : Apart i => A j.val)) : restrict ∅ a = b := by
    funext j
    exact (Finset.notMem_empty _ j.property).elim
  have hh : restrict ∅ x = restrict ∅ y := by
    funext j
    exact (Finset.notMem_empty _ j.property).elim
  simpa only [marg, hab, ite_true] using H ∅ hS b hh

/-- Given the deleted party first in its group, dividing by the nonzero
probability of the selected outcome preserves the remaining order. -/
noncomputable def conditionedOrderedBox (i : I) (o : Order (Apart i))
    (q : OrderedBox (Order.prepend i o) X A) (u : X i) (v : A i)
    (xRef : Config (fun j : Apart i => X j.val))
    (hm : 0 < ∑ a, orderedSlice i o q u v xRef a) :
    OrderedBox o (fun j : Apart i => X j.val) (fun j : Apart i => A j.val) where
  prob x a := orderedSlice i o q u v x a / ∑ b, orderedSlice i o q u v xRef b
  nonneg x a := div_nonneg (q.nonneg _ _) hm.le
  total x := by
    rw [← Finset.sum_div, orderedSlice_total_eq i o q u v x xRef]
    exact div_self hm.ne'
  causal := by
    classical
    intro k x y b hxy
    have h := orderedSlice_causal i o q u v k x y b hxy
    let m := ∑ a, orderedSlice i o q u v xRef a
    unfold marg at h ⊢
    have move (z : Config (fun j : Apart i => X j.val))
        (a : Config (fun j : Apart i => A j.val)) :
        (if restrict (o.prefix k) a = b then orderedSlice i o q u v z a / m else 0) =
        (if restrict (o.prefix k) a = b then orderedSlice i o q u v z a else 0) / m := by
      by_cases h : restrict (o.prefix k) a = b <;> simp [h]
    change (∑ a, if restrict (o.prefix k) a = b then orderedSlice i o q u v x a / m else 0) =
      ∑ a, if restrict (o.prefix k) a = b then orderedSlice i o q u v y a / m else 0
    simp_rw [move, ← Finset.sum_div, h]

#print axioms conditionedOrderedBox
end SingleCopyGisin.TimeOrdered
