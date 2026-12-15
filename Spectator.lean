module

public import Conditioning

@[expose] public section

namespace SingleCopyGisin
open scoped BigOperators
section Spectator

variable {I : Type} [Fintype I] [DecidableEq I]
variable {X A : I → Type} [∀ i, Fintype (A i)]

/-- For a cut group with one live party, condition on a fixed outcome at
every spectator and leave the live party's outcome unnormalized. -/
def spectatorSlice (q : Box X A) (i : I)
    (x : (j : Apart i) → X j) (a : (j : Apart i) → A j)
    (s : X i) (b : A i) : ℝ :=
  q.prob (joinAt i s x) (joinAt i b a)

theorem spectatorSlice_nonneg (q : Box X A) (i : I)
    (x : (j : Apart i) → X j) (a : (j : Apart i) → A j)
    (s : X i) (b : A i) : 0 ≤ spectatorSlice q i x a s b := q.nonneg _ _

theorem spectatorSlice_total_independent (q : Box X A) (i : I)
    (x : (j : Apart i) → X j) (a : (j : Apart i) → A j)
    (s t : X i) (b₀ : A i) :
    (∑ b : A i, spectatorSlice q i x a s b) =
      ∑ b : A i, spectatorSlice q i x a t b := by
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
      ∑ u : A i, spectatorSlice q i x a s u := by
    rw [← (Equiv.piSplitAt i A).symm.sum_comp
      (fun z : Config A => if restrict S z = b then q.prob (joinAt i s x) z else 0),
      Fintype.sum_prod_type]
    change (∑ u : A i, ∑ v : (j : Apart i) → A j,
      if restrict S (joinAt i u v) = b then q.prob (joinAt i s x) (joinAt i u v) else 0) = _
    simp only [slice,J,Finset.sum_ite_eq',Finset.mem_univ,if_true,spectatorSlice]
  rw [← grouping s, ← grouping t]
  exact q.noSignalling S _ _ b setEq

/-- Finite deterministic refinement of one live party's subnormalized
response. The mass is fixed by no-signalling, not by postselection. -/
noncomputable def spectatorResponse (q : Box X A) (i : I)
    (x : (j : Apart i) → X j) (a : (j : Apart i) → A j)
    (s₀ : X i) (b₀ : A i) : X i → A i → ℝ := by
  classical
  exact fun s b =>
    let m := ∑ b, spectatorSlice q i x a s₀ b
    if m = 0 then (if b = b₀ then 1 else 0) else spectatorSlice q i x a s b / m

theorem spectatorResponse_normalized (q : Box X A) (i : I)
    (x : (j : Apart i) → X j) (a : (j : Apart i) → A j)
    (s₀ s : X i) (b₀ : A i) :
    (∑ b, spectatorResponse q i x a s₀ b₀ s b) = 1 := by
  classical
  let m := ∑ b, spectatorSlice q i x a s₀ b
  change (∑ b : A i, if m = 0 then (if b = b₀ then 1 else 0)
    else spectatorSlice q i x a s b / m) = 1
  by_cases hm : m = 0
  · simp [hm,Finset.sum_ite_eq']
  · have h : (∑ b, spectatorSlice q i x a s b) = m :=
      spectatorSlice_total_independent q i x a s s₀ b₀
    simp only [hm,if_false]
    rw [← Finset.sum_div,h,div_self hm]

#print axioms spectatorSlice_total_independent
#print axioms spectatorResponse_normalized

theorem spectatorResponse_scale (q : Box X A) (i : I)
    (x : (j : Apart i) → X j) (a : (j : Apart i) → A j)
    (s₀ s : X i) (b₀ b : A i) :
    (∑ u, spectatorSlice q i x a s₀ u) * spectatorResponse q i x a s₀ b₀ s b =
    spectatorSlice q i x a s b := by
  classical
  let m := ∑ u, spectatorSlice q i x a s₀ u
  have h : (∑ u, spectatorSlice q i x a s u) = m :=
    spectatorSlice_total_independent q i x a s s₀ b₀
  change m * spectatorResponse q i x a s₀ b₀ s b = _
  by_cases hm : m = 0
  · have hle : spectatorSlice q i x a s b ≤ ∑ u, spectatorSlice q i x a s u :=
      Finset.single_le_sum (fun u _ => spectatorSlice_nonneg q i x a s u) (Finset.mem_univ b)
    rw [h,hm] at hle
    rw [hm,zero_mul]
    exact (le_antisymm hle (spectatorSlice_nonneg q i x a s b)).symm
  · have he : spectatorResponse q i x a s₀ b₀ s b = spectatorSlice q i x a s b / m := if_neg hm
    rw [he]
    field_simp

theorem spectatorResponse_nonneg (q : Box X A) (i : I)
    (x : (j : Apart i) → X j) (a : (j : Apart i) → A j)
    (s₀ s : X i) (b₀ b : A i) :
    0 ≤ spectatorResponse q i x a s₀ b₀ s b := by
  classical
  unfold spectatorResponse
  dsimp only
  split
  · split <;> norm_num
  · exact div_nonneg (spectatorSlice_nonneg q i x a s b)
      (Finset.sum_nonneg fun u _ => spectatorSlice_nonneg q i x a s₀ u)

#print axioms spectatorResponse_scale
#print axioms spectatorResponse_nonneg


theorem spectator_component_pair_factor
    {c : Cut I} (P : Component X A c) (i : c.val) (j : (c.valᶜ : Finset I))
    (xl : (u : Apart i) → X u) (al : (u : Apart i) → A u)
    (xr : (u : Apart j) → X u) (ar : (u : Apart j) → A u)
    (s₀ s : X i) (t₀ t : X j) (b₀ b : A i) (d₀ d : A j)
    (x : Config X) (a : Config A)
    (hs₁ : restrict c.val x = joinAt i s xl)
    (hs₂ : restrict c.valᶜ x = joinAt j t xr)
    (ha₁ : restrict c.val a = joinAt i b al)
    (ha₂ : restrict c.valᶜ a = joinAt j d ar) :
    P.prob x a =
      ((∑ u, spectatorSlice P.left i xl al s₀ u) *
       (∑ v, spectatorSlice P.right j xr ar t₀ v)) *
      (spectatorResponse P.left i xl al s₀ b₀ s b *
       spectatorResponse P.right j xr ar t₀ d₀ t d) := by
  unfold Component.prob
  rw [hs₁,hs₂,ha₁,ha₂]
  change spectatorSlice P.left i xl al s b * spectatorSlice P.right j xr ar t d = _
  rw [← spectatorResponse_scale P.left i xl al s₀ s b₀ b,
      ← spectatorResponse_scale P.right j xr ar t₀ t d₀ d]
  ring

#print axioms spectator_component_pair_factor

end Spectator
end SingleCopyGisin

