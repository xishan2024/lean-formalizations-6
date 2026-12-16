module
public import PrivateTimeOrderedInclusion
public import RankBipartite

@[expose] public section
namespace SingleCopyGisin.TimeOrdered
open scoped BigOperators

theorem nonsignalling_of_subsingleton {I : Type} [Fintype I] [DecidableEq I] [Subsingleton I]
    {X A : I → Type} [∀ i, Fintype (A i)] (P : Config X → Config A → ℝ)
    (hP : ∀ x, ∑ a, P x a = 1) : NoSignalling P := by
  classical
  intro s x y b hxy
  by_cases hs : s.Nonempty
  · obtain ⟨i,hi⟩ := hs
    have h : x = y := by
      funext j
      have e : j = i := Subsingleton.elim _ _
      subst j
      exact congrFun hxy ⟨i,hi⟩
    rw [h]
  · have hab (a : Config A) : restrict s a = b := by
      funext i
      exact (hs ⟨i.val,i.property⟩).elim
    simp only [hab,ite_true,hP]

def OrderedBox.toBoxOfSubsingleton {I : Type} [Fintype I] [DecidableEq I] [Subsingleton I]
    {X A : I → Type} [∀ i, Fintype (A i)] {o : Order I}
    (q : OrderedBox o X A) : Box X A :=
  ⟨q.prob,q.nonneg,q.total,nonsignalling_of_subsingleton _ q.total⟩

theorem cut_subsingleton_both (c : Cut (Fin 2)) :
    Subsingleton c.val ∧ Subsingleton (c.valᶜ : Finset (Fin 2)) := by
  have hlt (s : Finset (Fin 2)) (hs : s ≠ Finset.univ) : s.card ≤ 1 := by
    have h := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hs)
    simpa using h
  have H (s : Finset (Fin 2)) (hs : s ≠ Finset.univ) : Subsingleton s :=
    ⟨fun i j => Subtype.ext ((Finset.card_le_one.mp (hlt s hs)) i.val i.property j.val j.property)⟩
  refine ⟨H c.val c.property.2,H c.valᶜ ?_⟩
  intro e
  obtain ⟨i,hi⟩ := c.property.1
  have h : i ∈ c.valᶜ := e ▸ Finset.mem_univ _
  exact (Finset.mem_compl.mp h) hi

/-- For two parties, the ordered model class collapses back to NS₂:
a one-party response is nonsignalling irrespective of its local order. -/
noncomputable def orderInvariantK2_to_ns2_fin_two
    {X A : Fin 2 → Type} [∀ i, Fintype (A i)]
    {P : Config X → Config A → ℝ} (m : OrderInvariantK2 P) : NS2 P := by
  classical
  let o (c : Cut (Fin 2)) : LeftOrder c := Classical.choose (Order.exists_prefix (∅ : Finset c.val))
  let t (c : Cut (Fin 2)) : RightOrder c :=
    Classical.choose (Order.exists_prefix (∅ : Finset (c.valᶜ : Finset (Fin 2))))
  let M (c : Cut (Fin 2)) := m.ordered c (o c) (t c)
  let C := Σ c : Cut (Fin 2), Fin (M c).count
  let e := Fintype.equivFin C
  let W (l : C) := (M l.1).weight l.2
  let B (l : C) : Component X A l.1 := by
    letI := (cut_subsingleton_both l.1).1
    letI := (cut_subsingleton_both l.1).2
    exact ⟨((M l.1).component l.2).left.toBoxOfSubsingleton,
      ((M l.1).component l.2).right.toBoxOfSubsingleton⟩
  refine {
    count := Fintype.card C
    cut := fun j => (e.symm j).1
    weight := W ∘ e.symm
    weight_nonneg := fun j => (M (e.symm j).1).weight_nonneg _
    weight_total := ?_
    box := fun j => B (e.symm j)
    decomposes := ?_ }
  · change (∑ j, W (e.symm j)) = 1
    rw [e.symm.sum_comp, Fintype.sum_sigma]
    simpa only [W,M,m.ordered_mass] using m.mass_total
  · intro x a
    change P x a = ∑ j, W (e.symm j) * (B (e.symm j)).prob x a
    rw [e.symm.sum_comp (fun l => W l * (B l).prob x a),Fintype.sum_sigma,m.represents]
    apply Finset.sum_congr rfl
    intro c _
    rw [(M c).represents]
    rfl

theorem bipartite_orderInvariantK2_projective_witness {d : Fin 2 → ℕ}
    (ψ : PureState d) (hψ : Genuine ψ) : HasFiniteOrderInvariantK2Witness ψ := by
  obtain ⟨m,hm,U,hU⟩ := bipartite_original_projective_witness ψ hψ
  refine ⟨m,hm,U,?_⟩
  rintro ⟨q⟩
  exact hU ⟨orderInvariantK2_to_ns2_fin_two q⟩

#print axioms bipartite_orderInvariantK2_projective_witness
end SingleCopyGisin.TimeOrdered
