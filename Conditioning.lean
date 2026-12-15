module

public import SingleCopyGisin

@[expose] public section

namespace SingleCopyGisin
open scoped BigOperators
section Conditioning

variable {I : Type} [Fintype I] [DecidableEq I]
variable {X A : I → Type} [∀ i, Fintype (A i)]
abbrev Apart (i : I) := {j : I // j ≠ i}

def joinAt {D : I → Type} (i : I) (a : D i) (b : (j : Apart i) → D j) : Config D :=
  (Equiv.piSplitAt i D).symm (a,b)

@[simp] theorem joinAt_self {D : I → Type} (i : I) (a : D i) (b : (j : Apart i) → D j) :
    joinAt i a b i = a := by simp [joinAt, Equiv.piSplitAt_symm_apply]

@[simp] theorem joinAt_other {D : I → Type} (i : I) (a : D i) (b : (j : Apart i) → D j)
    (j : Apart i) : joinAt i a b j = b j := by
  simp [joinAt, Equiv.piSplitAt_symm_apply, j.property]

theorem sum_singleton_slice (i : I) [DecidableEq (A i)] (a : A i) (g : Config A → ℝ)
    (test : ((j : Apart i) → A j) → Prop) [DecidablePred test] :
    (∑ b : Config A, if b i = a ∧ test (fun j => b j) then g b else 0) =
      ∑ b : ((j : Apart i) → A j), if test b then g (joinAt i a b) else 0 := by
  classical
  rw [← (Equiv.piSplitAt i A).symm.sum_comp
    (fun b : Config A => if b i = a ∧ test (fun j => b j) then g b else 0),
    Fintype.sum_prod_type]
  change (∑ u : A i, ∑ b : ((j : Apart i) → A j),
    if joinAt i u b i = a ∧ test (fun j => joinAt i u b j) then g (joinAt i u b) else 0) = _
  have hj (u : A i) (b : (j : Apart i) → A j) : (fun j : Apart i => joinAt i u b j) = b :=
    funext (joinAt_other i u b)
  simp only [joinAt_self, hj, ite_and]
  have hh (u : A i) :
      (∑ b : (j : Apart i) → A j,
        if u = a then (if test b then g (joinAt i u b) else 0) else 0) =
      if u = a then (∑ b : (j : Apart i) → A j, if test b then g (joinAt i u b) else 0) else 0 := by
    by_cases he : u = a <;> simp [he]
  simp_rw [hh]
  simp [Finset.sum_ite_eq']

def conditionedProb (q : Box X A) (i : I) (x₀ : X i) (a₀ : A i)
    (x : (j : Apart i) → X j) (a : (j : Apart i) → A j) : ℝ :=
  q.prob (joinAt i x₀ x) (joinAt i a₀ a)

def supportWith (i : I) (S : Finset (Apart i)) : Finset I :=
  insert i (S.map ⟨Subtype.val, Subtype.val_injective⟩)

def joinSelected (i : I) (S : Finset (Apart i)) (a₀ : A i) (b : (j : S) → A j) :
    (j : supportWith i S) → A j :=
  fun j => if h : j.val = i then h.symm.rec a₀
    else b ⟨⟨j.val,h⟩, by
      have hj := Finset.mem_insert.mp j.2
      obtain hj | hj := hj
      · exact (h hj).elim
      · obtain ⟨k,hk,heq⟩ := Finset.mem_map.mp hj
        have ek : k = ⟨j.val,h⟩ := Subtype.ext heq
        simpa only [← ek] using hk⟩

omit [∀ i, Fintype (A i)] in
theorem restrict_supportWith_iff (i : I) (S : Finset (Apart i)) (a₀ : A i)
    (z : Config A) (b : (j : S) → A j) :
    restrict (supportWith i S) z = joinSelected i S a₀ b ↔
      z i = a₀ ∧ restrict S (fun j : Apart i => z j) = b := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have hh := congrFun h ⟨i, Finset.mem_insert_self _ _⟩
      simpa [restrict, joinSelected] using hh
    · funext j
      have hm : j.val.val ∈ supportWith i S := Finset.mem_insert_of_mem
        (Finset.mem_map.mpr ⟨j.val,j.2,rfl⟩)
      have hh := congrFun h ⟨j.val.val,hm⟩
      simpa [restrict, joinSelected, j.val.property] using hh
  · rintro ⟨h0,h1⟩
    funext j
    by_cases hj : j.val = i
    · obtain ⟨j,h⟩ := j
      change j = i at hj
      subst j
      simpa [restrict, joinSelected] using h0
    · simp only [restrict, joinSelected, dif_neg hj]
      have hm : (⟨j.val,hj⟩ : Apart i) ∈ S := by
        rcases Finset.mem_insert.mp j.2 with he | he
        · exact (hj he).elim
        · obtain ⟨k,hk,hk'⟩ := Finset.mem_map.mp he
          have ek : k = (⟨j.val,hj⟩ : Apart i) := Subtype.ext hk'
          simpa only [← ek] using hk
      exact congrFun h1 ⟨⟨j.val,hj⟩,hm⟩

theorem conditioned_prob_nonsignalling (q : Box X A) (i : I)
    (x₀ : X i) (a₀ : A i) :
    NoSignalling (conditionedProb q i x₀ a₀) := by
  classical
  intro S x y b hxy
  have hL : restrict (supportWith i S) (joinAt i x₀ x) =
      joinSelected i S x₀ (restrict S y) := by
    apply (restrict_supportWith_iff i S x₀ _ (restrict S y)).mpr
    refine ⟨joinAt_self _ _ _, ?_⟩
    simpa only [joinAt_other] using hxy
  have hR : restrict (supportWith i S) (joinAt i x₀ y) = joinSelected i S x₀ (restrict S y) :=
    (restrict_supportWith_iff i S x₀ _ (restrict S y)).mpr
      ⟨joinAt_self _ _ _, by simp only [joinAt_other]⟩
  have h := q.noSignalling (supportWith i S) (joinAt i x₀ x) (joinAt i x₀ y)
    (joinSelected i S a₀ b) (hL.trans hR.symm)
  simp_rw [restrict_supportWith_iff] at h
  rw [sum_singleton_slice i a₀ (q.prob (joinAt i x₀ x)) (fun t => restrict S t = b),
      sum_singleton_slice i a₀ (q.prob (joinAt i x₀ y)) (fun t => restrict S t = b)] at h
  exact h

#print axioms conditioned_prob_nonsignalling

theorem conditioned_total_eq (q : Box X A) (i : I) (x₀ : X i) (a₀ : A i)
    (x y : (j : Apart i) → X j) :
    (∑ a, conditionedProb q i x₀ a₀ x a) =
      ∑ a, conditionedProb q i x₀ a₀ y a := by
  classical
  let S : Finset (Apart i) := ∅
  let b : (j : S) → A j := fun j => False.elim (Finset.notMem_empty j.val j.2)
  have hab (a : (j : Apart i) → A j) : restrict S a = b := by
    funext j
    exact False.elim (Finset.notMem_empty j.val j.2)
  have hxy : restrict S x = restrict S y := by
    funext j
    exact False.elim (Finset.notMem_empty j.val j.2)
  simpa only [hab, if_true] using conditioned_prob_nonsignalling q i x₀ a₀ S x y b hxy

noncomputable def conditionedWeight (q : Box X A) (i : I) (x₀ : X i) (a₀ : A i)
    (xRef : (j : Apart i) → X j) :=
  ∑ a, conditionedProb q i x₀ a₀ xRef a

theorem conditionedWeight_nonneg (q : Box X A) (i : I) (x₀ : X i) (a₀ : A i)
    (xRef : (j : Apart i) → X j) : 0 ≤ conditionedWeight q i x₀ a₀ xRef :=
  Finset.sum_nonneg fun a _ => q.nonneg _ _

noncomputable def conditionedBox (q : Box X A) (i : I) (x₀ : X i) (a₀ : A i)
    (xRef : (j : Apart i) → X j) (hp : 0 < conditionedWeight q i x₀ a₀ xRef) :
    Box (fun j : Apart i => X j) (fun j : Apart i => A j) where
  prob x a := conditionedProb q i x₀ a₀ x a / conditionedWeight q i x₀ a₀ xRef
  nonneg x a := div_nonneg (q.nonneg _ _) hp.le
  total x := by
    rw [← Finset.sum_div, conditioned_total_eq q i x₀ a₀ x xRef]
    exact div_self hp.ne'
  noSignalling := by
    classical
    intro S x y b hxy
    have h := conditioned_prob_nonsignalling q i x₀ a₀ S x y b hxy
    have hh (x : Config (fun j : Apart i => X j)) (a : Config (fun j : Apart i => A j)) :
        (if restrict S a = b then conditionedProb q i x₀ a₀ x a /
          conditionedWeight q i x₀ a₀ xRef else 0) =
        (if restrict S a = b then conditionedProb q i x₀ a₀ x a else 0) /
          conditionedWeight q i x₀ a₀ xRef := by
      by_cases ha : restrict S a = b <;> simp [ha]
    dsimp only
    simp_rw [hh, ← Finset.sum_div]
    rw [h]

theorem conditionedProb_eq_zero_of_no_weight (q : Box X A) (i : I)
    (x₀ : X i) (a₀ : A i) (xRef x : (j : Apart i) → X j)
    (a : (j : Apart i) → A j) (h : conditionedWeight q i x₀ a₀ xRef = 0) :
    conditionedProb q i x₀ a₀ x a = 0 := by
  have hu := Finset.single_le_sum
    (fun b _ => q.nonneg (joinAt i x₀ x) (joinAt i a₀ b)) (Finset.mem_univ a)
  change conditionedProb q i x₀ a₀ x a ≤ ∑ b, conditionedProb q i x₀ a₀ x b at hu
  rw [conditioned_total_eq q i x₀ a₀ x xRef] at hu
  change conditionedProb q i x₀ a₀ x a ≤ conditionedWeight q i x₀ a₀ xRef at hu
  exact le_antisymm (h ▸ hu) (q.nonneg _ _)

#print axioms conditionedBox
#print axioms conditionedProb_eq_zero_of_no_weight

end Conditioning
end SingleCopyGisin
