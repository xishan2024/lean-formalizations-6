module
public import PrivateTimeOrderedCondition
public import PrivateTimeOrderedReindex
public import RankWordNS

@[expose] public section
namespace SingleCopyGisin.TimeOrdered
open scoped BigOperators

def finObserverOrder (n : ℕ) : Order (Fin n) where
  observers := List.finRange n
  nodup := List.nodup_finRange n
  complete := List.mem_finRange

private theorem order_eq_of_observers {I : Type} [Fintype I] (o t : Order I)
    (h : o.observers = t.observers) : o = t := by
  cases o
  cases t
  simp_all

theorem finObserverOrder_succ (n : ℕ) :
    finObserverOrder (n+1) = Order.prepend 0 ((finObserverOrder n).map (rankZeroApart n)) := by
  apply order_eq_of_observers
  simp only [finObserverOrder,Order.prepend,Order.map,List.finRange_succ,List.map_map]
  rfl

private theorem transport_ordered_prob {I : Type} [Fintype I] [DecidableEq I]
    {X A : I → Type} [∀ i, Fintype (A i)] {o t : Order I} (h : o = t)
    (q : OrderedBox o X A) (x : Config X) (a : Config A) :
    ((h ▸ q : OrderedBox t X A)).prob x a = q.prob x a := by
  subst t
  rfl

theorem orderedSlice_zero_of_zero_total
    {I : Type} [Fintype I] [DecidableEq I] {X A : I → Type} [∀ i, Fintype (A i)]
    (i : I) (o : Order (Apart i)) (q : OrderedBox (Order.prepend i o) X A) (u : X i) (v : A i)
    (xRef x : Config (fun j : Apart i => X j.val)) (a : Config (fun j : Apart i => A j.val))
    (h : ∑ b, orderedSlice i o q u v xRef b = 0) : orderedSlice i o q u v x a = 0 := by
  have hu := Finset.single_le_sum
    (fun b _ => q.nonneg (joinAt i u x) (joinAt i v b)) (Finset.mem_univ a)
  change orderedSlice i o q u v x a ≤ ∑ b, orderedSlice i o q u v x b at hu
  rw [orderedSlice_total_eq i o q u v x xRef,h] at hu
  exact le_antisymm hu (q.nonneg _ _)

theorem rankWord_prefix_of_ordered_box {n : ℕ} (d : Fin n → ℕ)
    (Q : OrderedBox (finObserverOrder n) (fun j => Basis (d j)) (fun j => Fin (d j))) :
    PrefixNoSignalling (fun U a => Q.prob (rankBasisConfig d U) ((rankWordEquiv d).symm a)) 1 := by
  classical
  induction n with
  | zero =>
    change Q.prob _ _ = 1
    simpa [Fintype.sum_unique] using! Q.total (rankBasisConfig d ())
  | succ n ih =>
    intro U
    let z : Fin (n+1) := 0
    have d0 : d z = d 0 := rfl
    let e := rankZeroApart n
    let o := (finObserverOrder n).map e
    let Q' : OrderedBox (Order.prepend z o) (fun j => Basis (d j)) (fun j => Fin (d j)) :=
      finObserverOrder_succ n ▸ Q
    have hpro (x : Config (fun j => Basis (d j))) (a : Word d) : Q'.prob x a = Q.prob x a :=
      transport_ordered_prob (finObserverOrder_succ n) Q x a
    obtain ⟨B⟩ : Nonempty ((j : Apart z) → Basis (d j.val)) := by
      refine ⟨fun j => ⟨fun a b => if a=b then 1 else 0,?_⟩⟩
      intro a b
      simp [Finset.sum_ite_eq', eq_comm]
    let w (a : Fin (d 0)) := ∑ b, orderedSlice z o Q' U a B b
    refine ⟨w,?_,?_⟩
    · unfold w orderedSlice
      simp_rw [hpro]
      calc
        _ = ∑ t : Fin (d z) × ((j : Apart z) → Fin (d j.val)),
            Q.prob (joinAt z U B) (joinAt z t.1 t.2) :=
          (Fintype.sum_prod_type (fun t : Fin (d z) × ((j : Apart z) → Fin (d j.val)) =>
            Q.prob (joinAt z U B) (joinAt z t.1 t.2))).symm
        _ = 1 := ((Equiv.piSplitAt z (fun j => Fin (d j))).symm.sum_comp
          (Q.prob (joinAt z U B))).trans (Q.total _)
    · intro a
      have EQ (V : LocalBasisTuple (dimensionsInOrder (fun j : Fin n => d j.succ)))
          (v : LocalWord (dimensionsInOrder (fun j : Fin n => d j.succ))) :
          Q.prob (rankBasisConfig d (U,V)) ((rankWordEquiv d).symm (a,v)) =
          orderedSlice z o Q' U a
            (reindexConfig (fun j : Apart z => Basis (d j.val)) e
              (rankBasisConfig (fun j : Fin n => d j.succ) V))
            (reindexConfig (fun j : Apart z => Fin (d j.val)) e
              ((rankWordEquiv (fun j : Fin n => d j.succ)).symm v)) := by
        unfold orderedSlice
        rw [hpro]
        rw [joinAt_rankZero_reindex,joinAt_rankZero_reindex]
        rfl
      by_cases h : 0 < w a
      · let c := conditionedOrderedBox z o Q' U a B h
        have H := rankWord_prefix_scale (ih (fun j : Fin n => d j.succ) (OrderedBox.reindexParties e (finObserverOrder n) c)) (w a)
        rw [mul_one] at H
        convert H using 1
        funext V v
        change Q.prob (rankBasisConfig d (U,V)) ((rankWordEquiv d).symm (a,v)) = _
        rw [EQ]
        change _ = w a * (_ / w a)
        rw [← mul_div_assoc, mul_div_cancel_left₀ _ h.ne']
      · have hz : w a = 0 :=
          le_antisymm (le_of_not_gt h) (Finset.sum_nonneg fun _ _ => Q'.nonneg _ _)
        rw [hz]
        have E : (fun V v => Q.prob (rankBasisConfig d (U,V)) ((rankWordEquiv d).symm (a,v))) =
            (fun (_ : LocalBasisTuple (dimensionsInOrder (fun j : Fin n => d j.succ)))
              (_ : LocalWord (dimensionsInOrder (fun j : Fin n => d j.succ))) => (0:ℝ)) := by
          funext V v
          rw [EQ]
          exact orderedSlice_zero_of_zero_total z o Q' U a B _ _ hz
        rw [E]
        exact rankWord_prefix_zero

#print axioms rankWord_prefix_of_ordered_box
end SingleCopyGisin.TimeOrdered
