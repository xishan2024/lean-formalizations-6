module
public import PrivateTimeOrderedModel

@[expose] public section
namespace SingleCopyGisin.TimeOrdered
open scoped BigOperators
variable {I : Type} [Fintype I] [DecidableEq I]
variable {X A : I → Type} [∀ i, Fintype (A i)]

noncomputable def localSet (s t : Finset I) : Finset s :=
  Finset.univ.filter fun i : s => i.val ∈ t

theorem mem_localSet (s t : Finset I) (i : s) :
    i ∈ localSet s t ↔ i.val ∈ t := by simp [localSet]

def localEvent (s t : Finset I) (b : (i : t) → A i) :
    (i : localSet s t) → A i.val := fun i => b ⟨i.val.val,(mem_localSet _ _ _).mp i.property⟩

theorem product_marg {S : Finset I}
    (L : Config (fun i : S => X i) → Config (fun i : S => A i) → ℝ)
    (R : Config (fun i : (Sᶜ : Finset I) => X i) →
      Config (fun i : (Sᶜ : Finset I) => A i) → ℝ)
    (s : Finset I) (x : Config X) (b : (i : s) → A i) :
    marg s (fun y a => L (restrict S y) (restrict S a) *
      R (restrict Sᶜ y) (restrict Sᶜ a)) x b =
    marg (localSet S s) L (restrict S x) (localEvent S s b) *
      marg (localSet Sᶜ s) R (restrict Sᶜ x) (localEvent Sᶜ s b) := by
  classical
  have test (a : Config A) :
      restrict s a = b ↔
      (restrict (localSet S s) (restrict S a) = localEvent S s b ∧
       restrict (localSet Sᶜ s) (restrict Sᶜ a) = localEvent Sᶜ s b) := by
    constructor
    · intro h
      constructor <;> funext i <;>
        exact congrFun h ⟨i.val.val,(mem_localSet _ _ _).mp i.property⟩
    · rintro ⟨hl,hr⟩
      funext i
      by_cases hi : i.val ∈ S
      · exact congrFun hl ⟨⟨i.val,hi⟩,(mem_localSet _ _ _).mpr i.property⟩
      · exact congrFun hr ⟨⟨i.val,Finset.mem_compl.mpr hi⟩,(mem_localSet _ _ _).mpr i.property⟩
  unfold marg
  simp_rw [test]
  let e := splitOutcome S A
  rw [← e.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro r _
  have hl : restrict S (e.symm (l,r)) = l := congrArg Prod.fst (e.apply_symm_apply (l,r))
  have hr : restrict Sᶜ (e.symm (l,r)) = r := congrArg Prod.snd (e.apply_symm_apply (l,r))
  rw [hl,hr]
  by_cases h₁ : restrict (localSet S s) l = localEvent S s b <;>
    by_cases h₂ : restrict (localSet Sᶜ s) r = localEvent Sᶜ s b <;> simp [h₁,h₂]

theorem OrderedCutDecomposition.marg_sum
    {c : Cut I} {o : LeftOrder c} {t : RightOrder c}
    {P : Config X → Config A → ℝ} (m : OrderedCutDecomposition c o t P)
    (s : Finset I) (x : Config X) (b : (i : s) → A i) :
    marg s P x b = ∑ k, m.weight k * marg s (m.component k).prob x b := by
  classical
  unfold marg
  simp_rw [m.represents]
  have he (a : Config A) : (if restrict s a = b then
    ∑ k, m.weight k * (m.component k).prob x a else 0) =
    ∑ k, m.weight k * (if restrict s a = b then (m.component k).prob x a else 0) := by
    by_cases hh : restrict s a = b
    · simp [hh]
    · simp [hh]
  simp_rw [he]
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]

/-- Although the individual responses need not be nonsignalling,
the shared cut contribution is: choose each part of the tested subset
as a prefix for its own group. -/
theorem OrderInvariantK2.contribution_noSignalling
    {P : Config X → Config A → ℝ} (m : OrderInvariantK2 P) (c : Cut I) :
    NoSignalling (m.contribution c) := by
  classical
  intro s x y b hxy
  change marg s (m.contribution c) x b = marg s (m.contribution c) y b
  obtain ⟨o,k,hk⟩ := Order.exists_prefix (localSet c.val s)
  obtain ⟨t,l,hl⟩ := Order.exists_prefix (localSet c.valᶜ s)
  rw [(m.ordered c o t).marg_sum, (m.ordered c o t).marg_sum]
  apply Finset.sum_congr rfl
  intro j _
  let q := (m.ordered c o t).component j
  change _ * marg s q.prob x b = _ * marg s q.prob y b
  unfold OrderedComponent.prob
  rw [product_marg, product_marg]
  have hleft : restrict (localSet c.val s) (restrict c.val x) =
      restrict (localSet c.val s) (restrict c.val y) := by
    funext i
    exact congrFun hxy ⟨i.val.val,(mem_localSet _ _ _).mp i.property⟩
  have hright : restrict (localSet c.valᶜ s) (restrict c.valᶜ x) =
      restrict (localSet c.valᶜ s) (restrict c.valᶜ y) := by
    funext i
    exact congrFun hxy ⟨i.val.val,(mem_localSet _ _ _).mp i.property⟩
  have prefixMarg (F : Type) [Fintype F] [DecidableEq F]
      (D B : F → Type) [∀ i, Fintype (B i)]
      (u : Order F) (box : OrderedBox u D B) (K : ℕ)
      (S : Finset F) (hS : u.prefix K = S)
      (v w : Config D) (hh : restrict S v = restrict S w) (bb : (i : S) → B i) :
      marg S box.prob v bb = marg S box.prob w bb := by
    subst S
    exact box.causal K v w bb hh
  rw [prefixMarg _ _ _ o q.left k _ hk _ _ hleft,
      prefixMarg _ _ _ t q.right l _ hl _ _ hright]

#print axioms OrderInvariantK2.contribution_noSignalling
end SingleCopyGisin.TimeOrdered
