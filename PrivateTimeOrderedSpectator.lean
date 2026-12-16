module
public import PrivateTimeOrderedModel
public import Spectator

@[expose] public section
namespace SingleCopyGisin.TimeOrdered
open scoped BigOperators
variable {I : Type} [Fintype I] [DecidableEq I]
variable {X A : I → Type} [∀ i, Fintype (A i)] {o : Order I}

def orderedSpectatorSlice (q : OrderedBox o X A) (i : I)
    (x : (j : Apart i) → X j) (a : (j : Apart i) → A j)
    (s : X i) (b : A i) : ℝ :=
  q.prob (joinAt i s x) (joinAt i b a)

theorem orderedSpectatorSlice_nonneg (q : OrderedBox o X A) (i : I)
    (x : (j : Apart i) → X j) (a : (j : Apart i) → A j)
    (s : X i) (b : A i) : 0 ≤ orderedSpectatorSlice q i x a s b := q.nonneg _ _

theorem orderedSpectatorSlice_total_independent (q : OrderedBox o X A) (i : I)
    (hi : ∃ k, o.prefix k = Finset.univ.erase i)
    (x : (j : Apart i) → X j) (a : (j : Apart i) → A j)
    (s t : X i) (b₀ : A i) :
    (∑ b : A i, orderedSpectatorSlice q i x a s b) =
      ∑ b : A i, orderedSpectatorSlice q i x a t b := by
  classical
  let S := Finset.univ.erase i
  have nei (j : S) : j.val ≠ i := (Finset.mem_erase.mp j.property).1
  let b : (j : S) → A j := restrict S (joinAt i b₀ a)
  have setEq : restrict S (joinAt i s x) = restrict S (joinAt i t x) := by
    funext j
    exact (joinAt_other i s x ⟨j.val,nei j⟩).trans (joinAt_other i t x ⟨j.val,nei j⟩).symm
  have slice (u : Config A) : restrict S u = b ↔ (fun j : Apart i => u j) = a := by
    constructor
    · intro h
      funext j
      let j' : S := ⟨j.val,Finset.mem_erase.mpr ⟨j.property,Finset.mem_univ _⟩⟩
      exact (congrFun h j').trans (joinAt_other i b₀ a j)
    · intro h
      funext j
      exact (congrFun h ⟨j.val,nei j⟩).trans (joinAt_other i b₀ a ⟨j.val,nei j⟩).symm
  have J (u : A i) (v : (j : Apart i) → A j) :
      (fun j : Apart i => joinAt i u v j) = v := funext (joinAt_other i u v)
  have grouping (s : X i) :
      (∑ z : Config A, if restrict S z = b then q.prob (joinAt i s x) z else 0) =
      ∑ u : A i, orderedSpectatorSlice q i x a s u := by
    rw [← (Equiv.piSplitAt i A).symm.sum_comp
      (fun z : Config A => if restrict S z = b then q.prob (joinAt i s x) z else 0),
      Fintype.sum_prod_type]
    change (∑ u : A i, ∑ v : (j : Apart i) → A j,
      if restrict S (joinAt i u v) = b then q.prob (joinAt i s x) (joinAt i u v) else 0) = _
    simp only [slice,J,Finset.sum_ite_eq',Finset.mem_univ,if_true,orderedSpectatorSlice]
  rw [← grouping s, ← grouping t]
  obtain ⟨k,hk⟩ := hi
  have exactPrefix (s' : Finset I) (he : o.prefix k = s')
      (bb : (j : s') → A j)
      (hs' : restrict s' (joinAt i s x) = restrict s' (joinAt i t x)) :
      marg s' q.prob (joinAt i s x) bb = marg s' q.prob (joinAt i t x) bb := by
    subst s'
    exact q.causal k _ _ _ hs'
  have h := exactPrefix S hk b setEq
  unfold marg at h
  exact h

/-- Finite deterministic refinement of one live party's subnormalized
response. The mass is fixed by no-signalling, not by postselection. -/
noncomputable def orderedSpectatorResponse (q : OrderedBox o X A) (i : I)
    (x : (j : Apart i) → X j) (a : (j : Apart i) → A j)
    (s₀ : X i) (b₀ : A i) : X i → A i → ℝ := by
  classical
  exact fun s b =>
    let m := ∑ b, orderedSpectatorSlice q i x a s₀ b
    if m = 0 then (if b = b₀ then 1 else 0) else orderedSpectatorSlice q i x a s b / m

theorem orderedSpectatorResponse_normalized (q : OrderedBox o X A) (i : I)
    (hi : ∃ k, o.prefix k = Finset.univ.erase i)
    (x : (j : Apart i) → X j) (a : (j : Apart i) → A j)
    (s₀ s : X i) (b₀ : A i) :
    (∑ b, orderedSpectatorResponse q i x a s₀ b₀ s b) = 1 := by
  classical
  let m := ∑ b, orderedSpectatorSlice q i x a s₀ b
  change (∑ b : A i, if m = 0 then (if b = b₀ then 1 else 0)
    else orderedSpectatorSlice q i x a s b / m) = 1
  by_cases hm : m = 0
  · simp [hm,Finset.sum_ite_eq']
  · have h : (∑ b, orderedSpectatorSlice q i x a s b) = m :=
      orderedSpectatorSlice_total_independent q i hi x a s s₀ b₀
    simp only [hm,if_false]
    rw [← Finset.sum_div,h,div_self hm]

#print axioms orderedSpectatorSlice_total_independent
#print axioms orderedSpectatorResponse_normalized

theorem orderedSpectatorResponse_scale (q : OrderedBox o X A) (i : I)
    (hi : ∃ k, o.prefix k = Finset.univ.erase i)
    (x : (j : Apart i) → X j) (a : (j : Apart i) → A j)
    (s₀ s : X i) (b₀ b : A i) :
    (∑ u, orderedSpectatorSlice q i x a s₀ u) * orderedSpectatorResponse q i x a s₀ b₀ s b =
    orderedSpectatorSlice q i x a s b := by
  classical
  let m := ∑ u, orderedSpectatorSlice q i x a s₀ u
  have h : (∑ u, orderedSpectatorSlice q i x a s u) = m :=
    orderedSpectatorSlice_total_independent q i hi x a s s₀ b₀
  change m * orderedSpectatorResponse q i x a s₀ b₀ s b = _
  by_cases hm : m = 0
  · have hle : orderedSpectatorSlice q i x a s b ≤ ∑ u, orderedSpectatorSlice q i x a s u :=
      Finset.single_le_sum (fun u _ => orderedSpectatorSlice_nonneg q i x a s u) (Finset.mem_univ b)
    rw [h,hm] at hle
    rw [hm,zero_mul]
    exact (le_antisymm hle (orderedSpectatorSlice_nonneg q i x a s b)).symm
  · have he : orderedSpectatorResponse q i x a s₀ b₀ s b = orderedSpectatorSlice q i x a s b / m := if_neg hm
    rw [he]
    field_simp

theorem orderedSpectatorResponse_nonneg (q : OrderedBox o X A) (i : I)
    (x : (j : Apart i) → X j) (a : (j : Apart i) → A j)
    (s₀ s : X i) (b₀ b : A i) :
    0 ≤ orderedSpectatorResponse q i x a s₀ b₀ s b := by
  classical
  unfold orderedSpectatorResponse
  dsimp only
  split
  · split <;> norm_num
  · exact div_nonneg (orderedSpectatorSlice_nonneg q i x a s b)
      (Finset.sum_nonneg fun u _ => orderedSpectatorSlice_nonneg q i x a s₀ u)

#print axioms orderedSpectatorResponse_scale
#print axioms orderedSpectatorResponse_nonneg



end SingleCopyGisin.TimeOrdered
