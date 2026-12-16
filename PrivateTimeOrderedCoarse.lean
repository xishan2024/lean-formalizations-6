module
public import PrivateTimeOrderedInclusion
public import RankQubitCompress

@[expose] public section
namespace SingleCopyGisin.TimeOrdered
open scoped BigOperators

section Coarse
variable {I : Type} [Fintype I] [DecidableEq I]
variable {X A B : I → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]

theorem coarse_prefixCausal {o : Order I} (q : ∀ i, A i → B i)
    {p : Config X → Config A → ℝ} (hp : PrefixCausal o p) :
    PrefixCausal o (coarseProb q p) := by
  classical
  intro k x y b hxy
  let S := o.prefix k
  change marg S (coarseProb q p) x b = marg S (coarseProb q p) y b
  unfold marg
  rw [sum_coarse_test, sum_coarse_test]
  have group (z : Config X) :
      (∑ a : Config A, if restrict S (mapOutcome q a) = b then p z a else 0) =
      ∑ u : (i : S) → A i, if (fun i : S => q i (u i)) = b then
        marg S p z u else 0 := by
    have hh (u : (i : S) → A i) :
        (if (fun i : S => q i (u i)) = b then
          (∑ a : Config A, if restrict S a = u then p z a else 0) else 0) =
        ∑ a : Config A, if restrict S a = u then
          (if (fun i : S => q i (u i)) = b then p z a else 0) else 0 := by
      split <;> simp_all
    unfold marg
    simp_rw [hh]
    rw [Finset.sum_comm]
    simp [Finset.sum_ite_eq',restrict,mapOutcome] <;> rfl
  rw [group x, group y]
  exact Finset.sum_congr rfl fun u _ => by rw [hp k x y u hxy]

noncomputable def OrderedBox.coarse {o : Order I} (p : OrderedBox o X A)
    (q : ∀ i, A i → B i) : OrderedBox o X B := by
  classical
  refine ⟨coarseProb q p.prob,?_,?_,coarse_prefixCausal q p.causal⟩
  · intro x b
    exact Finset.sum_nonneg fun a _ => by split; exact p.nonneg _ _; exact le_rfl
  · intro x
    simpa only [ite_true] using
      (sum_coarse_test q p.prob x (fun _ => True)).trans (by simpa using p.total x)

noncomputable def OrderedComponent.coarse {c : Cut I} {o : LeftOrder c} {t : RightOrder c}
    (p : OrderedComponent c o t X A) (q : ∀ i, A i → B i) : OrderedComponent c o t X B :=
  ⟨p.left.coarse (fun i : c.val => q i),p.right.coarse (fun i : (c.valᶜ : Finset I) => q i)⟩

theorem OrderedComponent.coarse_prob {c : Cut I} {o : LeftOrder c} {t : RightOrder c}
    (p : OrderedComponent c o t X A) (q : ∀ i, A i → B i) (x : Config X) (b : Config B) :
    coarseProb q p.prob x b = (p.coarse q).prob x b := by
  classical
  let S := c.val
  let e := splitOutcome S A
  rw [show coarseProb q p.prob x b =
    ∑ a, if mapOutcome q a = b then p.prob x a else 0 from rfl]
  have test (a : Config A) :
      mapOutcome q a = b ↔
      mapOutcome (fun i : S => q i) (restrict S a) = restrict S b ∧
      mapOutcome (fun i : (Sᶜ : Finset I) => q i) (restrict Sᶜ a) = restrict Sᶜ b := by
    constructor
    · intro h
      exact ⟨congrArg (restrict S) h,congrArg (restrict Sᶜ) h⟩
    · rintro ⟨l,r⟩
      exact (splitOutcome S B).injective (Prod.ext l r)
  simp_rw [test]
  rw [← e.symm.sum_comp,Fintype.sum_prod_type]
  change _ = coarseProb (fun i : S => q i) p.left.prob (restrict S x) (restrict S b) *
    coarseProb (fun i : (Sᶜ : Finset I) => q i) p.right.prob (restrict Sᶜ x) (restrict Sᶜ b)
  unfold coarseProb
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro r _
  have hl : restrict S (e.symm (l,r)) = l := congrArg Prod.fst (e.apply_symm_apply (l,r))
  have hr : restrict Sᶜ (e.symm (l,r)) = r := congrArg Prod.snd (e.apply_symm_apply (l,r))
  unfold OrderedComponent.prob
  change (if mapOutcome (fun i : S => q i) (restrict S (e.symm (l,r))) = restrict S b ∧
    mapOutcome (fun i : (Sᶜ : Finset I) => q i) (restrict Sᶜ (e.symm (l,r))) = restrict Sᶜ b then
    p.left.prob (restrict S x) (restrict S (e.symm (l,r))) *
      p.right.prob (restrict Sᶜ x) (restrict Sᶜ (e.symm (l,r))) else 0) = _
  rw [hl,hr]
  by_cases hL : mapOutcome (fun i : S => q i) l = restrict S b <;>
    by_cases hR : mapOutcome (fun i : (Sᶜ : Finset I) => q i) r = restrict Sᶜ b <;> simp [hL,hR]

noncomputable def OrderInvariantK2.coarse {p : Config X → Config A → ℝ}
    (M : OrderInvariantK2 p) (q : ∀ i, A i → B i) :
    OrderInvariantK2 (coarseProb q p) := by
  classical
  refine {
    contribution := fun c => coarseProb q (M.contribution c)
    mass := M.mass
    mass_total := M.mass_total
    ordered := fun c o t => {
      count := (M.ordered c o t).count
      weight := (M.ordered c o t).weight
      weight_nonneg := (M.ordered c o t).weight_nonneg
      component := fun j => ((M.ordered c o t).component j).coarse q
      represents := ?_ }
    ordered_mass := M.ordered_mass
    represents := ?_ }
  · rename_i c o
    intro x b
    let D := M.ordered c o t
    change coarseProb q (M.contribution c) x b = ∑ j, D.weight j * ((D.component j).coarse q).prob x b
    simp_rw [← OrderedComponent.coarse_prob]
    unfold coarseProb
    simp_rw [D.represents]
    simp_rw [Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    split <;> simp
  · intro x b
    unfold coarseProb
    simp_rw [M.represents]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    split <;> simp

end Coarse
end SingleCopyGisin.TimeOrdered
