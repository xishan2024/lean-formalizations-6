module
public import PrivateTimeOrderedReindex
public import PrivateTimeOrderedQubit
public import RankRefinement
public import RankSingleton

@[expose] public section
namespace SingleCopyGisin.TimeOrdered
open scoped BigOperators
open HighRank
variable {I : Type} [Fintype I] [DecidableEq I]
variable {X A : I → Type} [∀ i, Fintype (A i)]

def restPartiesEquiv (S : Finset I) (i : I) (h : ∀ j, j ∈ S ↔ j ≠ i) : Apart i ≃ S where
  toFun j := ⟨j.val,(h _).mpr j.property⟩
  invFun j := ⟨j.val,(h _).mp j.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem restrict_joinAt_rest (D : I → Type) (S : Finset I) (i : I)
    (h : ∀ j, j ∈ S ↔ j ≠ i) (v : D i) (f : Config (fun j : Apart i => D j.val)) :
    restrict S (joinAt i v f) =
      reindexConfig (fun j : S => D j.val) (restPartiesEquiv S i h) f := by
  funext j
  obtain ⟨k,rfl⟩ := (restPartiesEquiv S i h).surjective j
  erw [reindexConfig, Equiv.piCongrLeft_apply_apply]
  exact joinAt_other i v f k

theorem ordered_singleton_response (S : Finset I) (i : I) (hs : S = {i}) (o : Order S)
    (q : OrderedBox o (fun j : S => X j.val) (fun j : S => A j.val))
    (xRef : Config (fun j : Apart i => X j.val)) (aRef : Config (fun j : Apart i => A j.val)) :
    ∃ p : X i → A i → ℝ, (∀ x a, 0 ≤ p x a) ∧ (∀ x, ∑ a, p x a = 1) ∧
      ∀ u b x a, q.prob (restrict S (joinAt i u x)) (restrict S (joinAt i b a)) = p u b := by
  have hi : i ∈ S := hs ▸ Finset.mem_singleton_self i
  have hsolo (j : I) (hj : j ∈ S) : j = i := Finset.mem_singleton.mp (hs ▸ hj)
  let p (u : X i) (b : A i) := q.prob
    (restrict S (joinAt i u xRef)) (restrict S (joinAt i b aRef))
  have H (D : I → Type) (v : D i) (f g : Config (fun j : Apart i => D j.val)) :
      restrict S (joinAt i v f) = restrict S (joinAt i v g) := by
    funext j
    have hji := hsolo j.val j.property
    change joinAt i v f j.val = joinAt i v g j.val
    rw [hji,joinAt_self,joinAt_self]
  let EA : A i ≃ ((j : S) → A j.val) :=
    { toFun := fun a => restrict S (joinAt i a aRef)
      invFun := fun a => a ⟨i,hi⟩
      left_inv := fun a => joinAt_self i a aRef
      right_inv := fun a => by
        funext j
        have hji : j = ⟨i,hi⟩ := Subtype.ext (hsolo j.val j.property)
        subst j
        exact joinAt_self i _ aRef }
  refine ⟨p,fun _ _ => q.nonneg _ _,?_, ?_⟩
  · intro u
    exact (EA.sum_comp (q.prob (restrict S (joinAt i u xRef)))).trans (q.total _)
  · intro u b x a
    rw [H X u x xRef,H A b a aRef]

abbrev SingletonCut (i : I) := {c : Cut I // c.val = {i} ∨ c.valᶜ = {i}}

theorem OrderInvariantK2.singleton_response_mixture {P : Config X → Config A → ℝ}
    (M : OrderInvariantK2 P) (i : I) (c : SingletonCut i) (restOrder : Order (Apart i))
    (xRef : Config (fun j : Apart i => X j.val)) (aRef : Config (fun j : Apart i => A j.val)) :
    ∃ (n : ℕ) (w : Fin n → ℝ) (L : Fin n → X i → A i → ℝ)
      (R : Fin n → OrderedBox restOrder (fun j : Apart i => X j.val) (fun j : Apart i => A j.val)),
      (∀ k, 0 ≤ w k) ∧ (∀ k u b, 0 ≤ L k u b) ∧ (∀ k u, ∑ b, L k u b = 1) ∧
      ∀ u b x a, M.contribution c.val (joinAt i u x) (joinAt i b a) =
        ∑ k, w k * (L k u b * (R k).prob x a) := by
  rcases c.property with hs | hs
  · have hS (j : I) : j ∈ (c.val.valᶜ : Finset I) ↔ j ≠ i := by simp [hs]
    let e := restPartiesEquiv c.val.valᶜ i hS
    obtain ⟨o,-⟩ := Order.exists_prefix (∅ : Finset c.val.val)
    let D := M.ordered c.val o (restOrder.map e)
    have H (k : Fin D.count) :=
      ordered_singleton_response c.val.val i hs o (D.component k).left xRef aRef
    choose l h0 h1 hl using H
    let R (k : Fin D.count) := (D.component k).right.reindexParties e restOrder
    refine ⟨D.count,D.weight,l,R,D.weight_nonneg,h0,h1,?_⟩
    intro u b x a
    rw [D.represents]
    apply Finset.sum_congr rfl
    intro k _
    unfold OrderedComponent.prob
    rw [hl,restrict_joinAt_rest X _ i hS,restrict_joinAt_rest A _ i hS]
    rfl
  · have hS (j : I) : j ∈ c.val.val ↔ j ≠ i := by
      have he := congrArg (fun s : Finset I => sᶜ) hs
      rw [compl_compl] at he
      simp [he]
    let e := restPartiesEquiv c.val.val i hS
    obtain ⟨t,-⟩ := Order.exists_prefix (∅ : Finset (c.val.valᶜ : Finset I))
    let D := M.ordered c.val (restOrder.map e) t
    have H (k : Fin D.count) :=
      ordered_singleton_response c.val.valᶜ i hs t (D.component k).right xRef aRef
    choose l h0 h1 hl using H
    let R (k : Fin D.count) := (D.component k).left.reindexParties e restOrder
    refine ⟨D.count,D.weight,l,R,D.weight_nonneg,h0,h1,?_⟩
    intro u b x a
    rw [D.represents]
    apply Finset.sum_congr rfl
    intro k _
    unfold OrderedComponent.prob
    rw [hl,restrict_joinAt_rest X _ i hS,restrict_joinAt_rest A _ i hS,mul_comm (l k u b)]
    rfl

noncomputable def singletonCutWeight {P : Config X → Config A → ℝ}
    (M : OrderInvariantK2 P) (i : I) (u : X i) (b : A i)
    (x : Config (fun j : Apart i => X j.val)) (a : Config (fun j : Apart i => A j.val)) : ℝ := by
  classical
  exact ∑ c : Cut I, if c.val = {i} ∨ c.valᶜ = {i} then
    M.contribution c (joinAt i u x) (joinAt i b a) else 0

theorem singletonCutWeight_le {P : Config X → Config A → ℝ}
    (M : OrderInvariantK2 P) (i : I) (u : X i) (b : A i)
    (x : Config (fun j : Apart i => X j.val)) (a : Config (fun j : Apart i => A j.val)) :
    singletonCutWeight M i u b x a ≤ P (joinAt i u x) (joinAt i b a) := by
  classical
  rw [M.represents]
  apply Finset.sum_le_sum
  intro c _
  split
  · exact le_rfl
  · exact M.contribution_nonneg c _ _

/-- Every singleton term uses the same chosen order of the remaining
parties; the one-site side may be refined to deterministic strategies. -/
theorem OrderInvariantK2.singleton_deterministic_response {P : Config X → Config A → ℝ}
    (M : OrderInvariantK2 P) (i : I) [Fintype (X i)] [DecidableEq (X i)] [DecidableEq (A i)]
    (restOrder : Order (Apart i)) (xRef : Config (fun j : Apart i => X j.val))
    (aRef : Config (fun j : Apart i => A j.val)) :
    ∃ (J : Type) (hJ : Fintype J) (w : J → ℝ) (D : J → X i → A i)
      (R : J → OrderedBox restOrder (fun j : Apart i => X j.val) (fun j : Apart i => A j.val)),
      letI := hJ
      (∀ z, 0 ≤ w z) ∧ ∀ u b x a,
        (∑ z, if D z u = b then w z * (R z).prob x a else 0) = singletonCutWeight M i u b x a := by
  classical
  have H (c : SingletonCut i) := M.singleton_response_mixture i c restOrder xRef aRef
  choose n w L R hw hL hsum he using H
  let J := Σ c : SingletonCut i, Fin (n c) × (X i → A i)
  let W (j : J) := w j.1 j.2.1 * strategyWeight (L j.1 j.2.1) j.2.2
  let D (j : J) := j.2.2
  let Q (j : J) := R j.1 j.2.1
  refine ⟨J,inferInstance,W,D,Q,fun j => mul_nonneg (hw _ _) (strategyWeight_nonneg _ (hL _ _) _),?_⟩
  intro u b x a
  rw [Fintype.sum_sigma]
  simp_rw [Fintype.sum_prod_type]
  have H (c : SingletonCut i) (k : Fin (n c)) :
      (∑ v : X i → A i, if D ⟨c,k,v⟩ u = b then W ⟨c,k,v⟩ * (Q ⟨c,k,v⟩).prob x a else 0) =
        w c k * (L c k u b * (R c k).prob x a) := by
    have e : (∑ v : X i → A i, if D ⟨c,k,v⟩ u = b then W ⟨c,k,v⟩ * (Q ⟨c,k,v⟩).prob x a else 0) =
        (w c k * (R c k).prob x a) * wm (strategyWeight (L c k)) (fun v => v u = b) := by
      unfold wm
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      by_cases hv : v u = b <;> simp [hv,D,Q,W] <;> ring
    rw [e,strategyWeight_marginal _ (hsum c k)]
    ring
  simp_rw [H,← he]
  unfold singletonCutWeight
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_subtype
  intro j
  simp

#print axioms OrderInvariantK2.singleton_deterministic_response
end SingleCopyGisin.TimeOrdered
