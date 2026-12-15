module

public import RankWordBridge
public import RankRelabel
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

namespace SingleCopyGisin
open scoped BigOperators

def rankBasisConfig : {n : ℕ} → (d : Fin n → ℕ) →
    LocalBasisTuple (dimensionsInOrder d) → (i : Fin n) → Basis (d i)
  | 0, _, _ => fun j => Fin.elim0 j
  | _+1, d, B => Fin.cases B.1 (rankBasisConfig (fun i => d i.succ) B.2)

@[simp] theorem basisTuple_config {n : ℕ} (d : Fin n → ℕ)
    (U : LocalBasisTuple (dimensionsInOrder d)) : rankBasisTuple d (rankBasisConfig d U) = U := by
  induction n with
  | zero => cases U; rfl
  | succ n ih =>
    apply Prod.ext
    · rfl
    · exact ih (fun i => d i.succ) U.2

@[simp] theorem basisConfig_tuple {n : ℕ} (d : Fin n → ℕ)
    (U : (i : Fin n) → Basis (d i)) : rankBasisConfig d (rankBasisTuple d U) = U := by
  induction n with
  | zero => funext j; exact Fin.elim0 j
  | succ n ih =>
    funext j
    refine Fin.cases rfl (fun l => ?_) j
    exact congrFun (ih (fun i => d i.succ) (fun i => U i.succ)) l

def rankZeroApart (n : ℕ) : Fin n ≃ Apart (0 : Fin (n+1)) where
  toFun j := ⟨j.succ, Fin.succ_ne_zero j⟩
  invFun j := j.val.pred j.property
  left_inv j := Fin.pred_succ j
  right_inv j := Subtype.ext (Fin.succ_pred j.val j.property)

theorem joinAt_rankZero_reindex {n : ℕ} {D : Fin (n+1) → Type}
    (s : D 0) (x : (j : Fin n) → D j.succ) :
    joinAt (0 : Fin (n+1)) s (reindexConfig (fun j : Apart (0 : Fin (n+1)) => D j.val)
      (rankZeroApart n) x) = Fin.cases s x := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · simpa using (joinAt_self (D := D) (0 : Fin (n+1)) s _)
  · have h := joinAt_other (D := D) (0 : Fin (n+1)) s
        (reindexConfig (fun j : Apart (0 : Fin (n+1)) => D j.val) (rankZeroApart n) x)
        (rankZeroApart n k)
    simpa only [reindexConfig, Equiv.piCongrLeft_apply_apply] using! h

theorem rankWord_prefix_zero {ks : List ℕ} :
    PrefixNoSignalling (fun (_ : LocalBasisTuple ks) (_ : LocalWord ks) => (0:ℝ)) 0 := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    intro U
    exact ⟨fun _ => 0,by simp, fun _ => ih⟩

theorem rankWord_prefix_scale {ks : List ℕ} {p : LocalBasisTuple ks → LocalWord ks → ℝ}
    {m : ℝ} (h : PrefixNoSignalling p m) (C : ℝ) :
    PrefixNoSignalling (fun x a => C*p x a) (C*m) := by
  induction ks generalizing m with
  | nil => exact congrArg (C * ·) h
  | cons k ks ih =>
    intro U
    obtain ⟨w,hw,H⟩ := h U
    refine ⟨fun a => C*w a,by rw [← Finset.mul_sum, hw],fun i => ?_⟩
    exact ih (H i)

/-- Every actual nonsignalling box in the ordered dependent coordinates
satisfies the recursively required prefix law on projective-tree outcomes. -/
theorem rankWord_prefix_of_box {n : ℕ} (d : Fin n → ℕ)
    (Q : Box (fun j => Basis (d j)) (fun j => Fin (d j))) :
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
    obtain ⟨B⟩ : Nonempty ((j : Apart z) → Basis (d j.val)) := by
      refine ⟨fun j => ⟨fun a b => if a=b then 1 else 0,?_⟩⟩
      intro a b
      simp [Finset.sum_ite_eq', eq_comm]
    let w (a : Fin (d 0)) := conditionedWeight Q z U a B
    refine ⟨w,?_,?_⟩
    · unfold w conditionedWeight conditionedProb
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
          conditionedProb Q z U a
            (reindexConfig (fun j : Apart z => Basis (d j.val)) e
              (rankBasisConfig (fun j : Fin n => d j.succ) V))
            (reindexConfig (fun j : Apart z => Fin (d j.val)) e
              ((rankWordEquiv (fun j : Fin n => d j.succ)).symm v)) := by
        unfold conditionedProb
        rw [joinAt_rankZero_reindex,joinAt_rankZero_reindex]
        rfl
      by_cases h : 0 < w a
      · let c := conditionedBox Q z U a B h
        have H := rankWord_prefix_scale (ih (fun j : Fin n => d j.succ) (c.reindexParties e)) (w a)
        rw [mul_one] at H
        convert H using 1
        funext V v
        change Q.prob (rankBasisConfig d (U,V)) ((rankWordEquiv d).symm (a,v)) = _
        rw [EQ]
        change _ = w a * (_ / w a)
        rw [← mul_div_assoc, mul_div_cancel_left₀ _ h.ne']
      · have hz : w a = 0 :=
          le_antisymm (le_of_not_gt h) (conditionedWeight_nonneg Q z U a B)
        rw [hz]
        have E : (fun V v => Q.prob (rankBasisConfig d (U,V)) ((rankWordEquiv d).symm (a,v))) =
            (fun (_ : LocalBasisTuple (dimensionsInOrder (fun j : Fin n => d j.succ)))
              (_ : LocalWord (dimensionsInOrder (fun j : Fin n => d j.succ))) => (0:ℝ)) := by
          funext V v
          rw [EQ]
          exact conditionedProb_eq_zero_of_no_weight Q z U a B _ _ hz
        rw [E]
        exact rankWord_prefix_zero

end SingleCopyGisin
#print axioms SingleCopyGisin.rankWord_prefix_of_box
