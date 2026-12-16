module
public import PrivateTimeOrderedDelete
public import PrivateTimeOrderedSingleton
public import PrivateTimeOrderedCompact

@[expose] public section
namespace SingleCopyGisin.TimeOrdered
open scoped BigOperators
variable {I : Type} [Fintype I] [DecidableEq I]
variable {X A : I → Type} [∀ i, Fintype (A i)]

noncomputable instance goodCutFintype (i : I) : Fintype (GoodCut i) :=
  Fintype.ofFinite _

noncomputable instance goodCutFiberFintype (i : I) (c : Cut (Apart i)) :
    Fintype {j : GoodCut i // cutAfterDelete i j = c} := Fintype.ofFinite _

theorem split_contribution_on_delete {P : Config X → Config A → ℝ}
    (M : OrderInvariantK2 P) (i : I) (u : X i) (b : A i)
    (x : Config (fun j : Apart i => X j.val)) (a : Config (fun j : Apart i => A j.val)) :
    P (joinAt i u x) (joinAt i b a) =
      (∑ c : GoodCut i, M.contribution c.val (joinAt i u x) (joinAt i b a)) +
        singletonCutWeight M i u b x a := by
  classical
  rw [M.represents]
  unfold singletonCutWeight
  rw [← Finset.sum_subtype (Finset.univ.filter (fun c : Cut I => Proper (awayCut c.val i)))
    (fun c => by simp) (fun c => M.contribution c (joinAt i u x) (joinAt i b a)),
    Finset.sum_filter,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  by_cases h : c.val = {i} ∨ c.valᶜ = {i} <;>
    simp [goodCut_iff_not_singleton,h]

theorem split_good_cut_sum {i : I} (f : GoodCut i → ℝ) :
    (∑ c : Cut (Apart i), ∑ j : {j : GoodCut i // cutAfterDelete i j = c}, f j.val) =
      ∑ j, f j := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (cutAfterDelete i) f]
  apply Finset.sum_congr rfl
  intro c _
  symm
  exact Finset.sum_subtype _ (fun j => by simp) f

/-- Conditioning removes only the selected singleton contributions. A
normalized model of the other contributions remains in the same class,
and is within the discarded normalized mass of the physical conditional. -/
theorem OrderInvariantK2.condition_close {P : Config X → Config A → ℝ}
    (M : OrderInvariantK2 P) (i : I) (u : X i) (b : A i)
    (xRef : Config (fun j : Apart i => X j.val)) (aRef : Config (fun j : Apart i => A j.val))
    (m δ : ℝ) (hm : 0 < m) (hδ : δ < 1)
    (ht : ∀ x, ∑ a, P (joinAt i u x) (joinAt i b a) = m)
    (hb : (∑ a, singletonCutWeight M i u b xRef a) ≤ m*δ) :
    ∃ q : Config (fun j : Apart i => X j.val) → Config (fun j : Apart i => A j.val) → ℝ,
      Nonempty (OrderInvariantK2 q) ∧ ∀ x a, |P (joinAt i u x) (joinAt i b a)/m - q x a| ≤ δ := by
  classical
  let p (c : GoodCut i) (x : Config (fun j : Apart i => X j.val))
      (a : Config (fun j : Apart i => A j.val)) :=
    M.contribution c.val (joinAt i u x) (joinAt i b a)
  let s := ∑ a, singletonCutWeight M i u b xRef a
  let f (c : GoodCut i) := ∑ a, p c xRef a
  let w := ∑ c, f c
  have hp0 c x a : 0 ≤ p c x a := M.contribution_nonneg c.val _ _
  have hs0 (x : Config (fun j : Apart i => X j.val)) (a : Config (fun j : Apart i => A j.val)) :
      0 ≤ singletonCutWeight M i u b x a := by
    unfold singletonCutWeight
    exact Finset.sum_nonneg fun c _ => by split; exact M.contribution_nonneg c _ _; exact le_rfl
  have hf (c : GoodCut i) (x : Config (fun j : Apart i => X j.val)) : (∑ a, p c x a) = f c := by
    obtain ⟨o,-⟩ := Order.exists_prefix (∅ : Finset (cutAfterDelete i c).val)
    obtain ⟨t,-⟩ := Order.exists_prefix (∅ : Finset ((cutAfterDelete i c).valᶜ : Finset (Apart i)))
    obtain ⟨D,hD⟩ := M.conditioned_good_cut i c u b xRef aRef o t
    have he (a : Config (fun j : Apart i => A j.val)) :
        p c x a = ∑ k, D.weight k * (D.component k).prob x a := D.represents x a
    simp_rw [he]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum,orderedComp_total,mul_one]
    exact hD
  have htot (x : Config (fun j : Apart i => X j.val)) :
      m = w + ∑ a, singletonCutWeight M i u b x a := by
    rw [← ht x]
    simp_rw [split_contribution_on_delete M i u b x,Finset.sum_add_distrib]
    change (∑ a, ∑ c, p c x a) + _ = _
    rw [Finset.sum_comm]
    simp_rw [hf]
    rfl
  have hws : m = w + s := htot xRef
  have hw : 0 < w := by
    have hmul := mul_lt_mul_of_pos_left hδ hm
    change s ≤ m*δ at hb
    linarith
  have hs (x : Config (fun j : Apart i => X j.val)) :
      (∑ a, singletonCutWeight M i u b x a) = s := by linarith [htot x]
  let q (x : Config (fun j : Apart i => X j.val)) (a : Config (fun j : Apart i => A j.val)) :=
    (∑ j : GoodCut i, p j x a)/w
  refine ⟨q,?_,?_⟩
  · let J (c : Cut (Apart i)) := {j : GoodCut i // cutAfterDelete i j = c}
    let Q (c : Cut (Apart i)) (x : Config (fun j : Apart i => X j.val))
        (a : Config (fun j : Apart i => A j.val)) := (∑ j : J c, p j.val x a)/w
    let W (c : Cut (Apart i)) := (∑ j : J c, f j.val)/w
    have Hall (c : Cut (Apart i)) (j : J c) (o : LeftOrder c) (t : RightOrder c) :
        ∃ D : OrderedCutDecomposition c o t (p j.val),
          ∑ k, D.weight k = f j.val := by
      have H (k : GoodCut i) (c' : Cut (Apart i)) (he : cutAfterDelete i k = c')
          (o' : LeftOrder c') (t' : RightOrder c') :
          ∃ D : OrderedCutDecomposition c' o' t' (p k), ∑ l, D.weight l = f k := by
        subst c'
        exact M.conditioned_good_cut i k u b xRef aRef o' t'
      exact H j.val c j.property o t
    choose D hD using Hall
    refine ⟨{
      contribution := Q
      mass := W
      mass_total := ?_
      ordered := fun c o t => {
        count := Fintype.card (Σ j : J c, Fin (D c j o t).count)
        weight := fun k =>
          let l := (Fintype.equivFin (Σ j : J c, Fin (D c j o t).count)).symm k
          (D c l.1 o t).weight l.2 / w
        weight_nonneg := fun k => div_nonneg ((D c _ o t).weight_nonneg _) hw.le
        component := fun k =>
          let l := (Fintype.equivFin (Σ j : J c, Fin (D c j o t).count)).symm k
          (D c l.1 o t).component l.2
        represents := ?_ }
      ordered_mass := ?_
      represents := ?_ }⟩
    · unfold W
      rw [← Finset.sum_div,split_good_cut_sum, div_self hw.ne']
    · intro x a
      let e := Fintype.equivFin (Σ j : J c, Fin (D c j o t).count)
      change Q c x a = ∑ k, (D c (e.symm k).1 o t).weight (e.symm k).2 /
        w * ((D c (e.symm k).1 o t).component (e.symm k).2).prob x a
      rw [e.symm.sum_comp (fun z => (D c z.1 o t).weight z.2 /
        w * ((D c z.1 o t).component z.2).prob x a),Fintype.sum_sigma]
      unfold Q
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      rw [(D c j o t).represents,Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ => mul_div_right_comm _ _ _
    · intro c o t
      let e := Fintype.equivFin (Σ j : J c, Fin (D c j o t).count)
      change (∑ k, (D c (e.symm k).1 o t).weight (e.symm k).2 / w) = W c
      rw [e.symm.sum_comp (fun z => (D c z.1 o t).weight z.2 / w),Fintype.sum_sigma]
      simp_rw [← Finset.sum_div,hD]
      rfl
    · intro x a
      unfold q Q
      rw [← Finset.sum_div]
      exact congrArg (fun z : ℝ => z/w) (split_good_cut_sum (i := i) (fun j => p j x a)).symm
  · intro x a
    have hsa : singletonCutWeight M i u b x a ≤ s := by
      rw [← hs x]
      exact Finset.single_le_sum (f := fun a => singletonCutWeight M i u b x a)
        (fun a _ => hs0 x a) (Finset.mem_univ a)
    have hga : (∑ c : GoodCut i, p c x a) ≤ w := by
      apply Finset.sum_le_sum
      intro c _
      rw [← hf c x]
      exact Finset.single_le_sum (fun b _ => hp0 c x b) (Finset.mem_univ a)
    have hq01 : q x a ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Finset.sum_nonneg fun c _ => hp0 c x a) hw.le,(div_le_one hw).mpr hga⟩
    have hδa : s/m ≤ δ := (div_le_iff₀ hm).mpr (by simpa [mul_comm] using hb)
    have hsa0 : 0 ≤ s := Finset.sum_nonneg fun a _ => hs0 xRef a
    have hmixed : P (joinAt i u x) (joinAt i b a) / m - q x a =
        singletonCutWeight M i u b x a / m - (s/m)*q x a := by
      rw [split_contribution_on_delete M i u b x a]
      change (((∑ c : GoodCut i, p c x a) + singletonCutWeight M i u b x a)/m) -
        (∑ c : GoodCut i, p c x a)/w = _
      unfold q
      field_simp
      rw [hws]
      ring
    rw [hmixed,abs_le]
    constructor
    · linarith [div_nonneg (hs0 x a) hm.le,
        mul_le_mul_of_nonneg_left hq01.2 (div_nonneg hsa0 hm.le)]
    · linarith [(div_le_div_iff_of_pos_right hm).mpr hsa,
        mul_nonneg (div_nonneg hsa0 hm.le) hq01.1]

#print axioms OrderInvariantK2.condition_close
end SingleCopyGisin.TimeOrdered
