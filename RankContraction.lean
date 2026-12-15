module

public import Conditioning
public import RankOneFiber

@[expose] public section

namespace SingleCopyGisin
open scoped BigOperators
open Filter

variable {n : ℕ} {d : Fin n → ℕ}

abbrev RWord (d : Fin n → ℕ) (i : Fin n) := (j : Apart i) → Fin (d j)

noncomputable def rankContract (ψ : PureState d) (i : Fin n) (x : Fin (d i) → ℂ)
    (z : RWord d i) : ℂ := ∑ k, x k * ψ.amp (joinAt i k z)

def rankContractGenuine (ψ : PureState d) (i : Fin n) (x : Fin (d i) → ℂ) : Prop :=
  ∀ S : Cut (Apart i), ¬ ∃ u : ((j : S.val) → Fin (d j.val.val)) → ℂ,
      ∃ v : ((j : (S.valᶜ : Finset (Apart i))) → Fin (d j.val.val)) → ℂ,
        ∀ z : RWord d i, rankContract ψ i x z = u (restrict S.val z) * v (restrict S.valᶜ z)

private def mergeRest (i : Fin n) (S : Finset (Apart i))
    (u : (j : S) → Fin (d j.val.val))
    (v : (j : (Sᶜ : Finset (Apart i))) → Fin (d j.val.val)) : RWord d i :=
  fun j => if h : j ∈ S then u ⟨j,h⟩ else v ⟨j,Finset.mem_compl.mpr h⟩

private theorem mergeRest_restrict (i : Fin n) (S : Finset (Apart i)) (z : RWord d i) :
    mergeRest i S (restrict S z) (restrict Sᶜ z) = z := by
  funext j
  unfold mergeRest restrict
  split <;> rfl

private def cutEmb (i : Fin n) : Apart i ↪ Fin n := ⟨Subtype.val, Subtype.val_injective⟩

private def cutLift (i : Fin n) (S : Finset (Apart i)) : Finset (Fin n) := S.map (cutEmb i)

private theorem cutLift_mem (i : Fin n) (S : Finset (Apart i)) (j : Apart i) :
    j.val ∈ cutLift i S ↔ j ∈ S := Finset.mem_map' (cutEmb i)

private theorem cutLift_excludes (i : Fin n) (S : Finset (Apart i)) : i ∉ cutLift i S := by
  intro hi
  obtain ⟨j,_,hj⟩ := Finset.mem_map.mp hi
  exact j.property hj

private theorem cutLift_nonempty (i : Fin n) {S : Finset (Apart i)} (h : S.Nonempty) :
    (cutLift i S).Nonempty := h.map

private theorem joinAt_roundtrip (i : Fin n) (z : Word d) :
    joinAt i (z i) (fun j : Apart i => z j.val) = z := by
  funext j
  by_cases h : j = i
  · rw [h,joinAt_self]
  · exact joinAt_other (D := fun j => Fin (d j)) i (z i) (fun j : Apart i => z j.val) ⟨j,h⟩

private theorem left_factor_forbidden (ψ : PureState d) (hψ : Genuine ψ) (i : Fin n)
    (S : Cut (Apart i)) :
    ¬ ∃ u : ((j : S.val) → Fin (d j.val.val)) → ℂ,
      ∃ V : Fin (d i) → ((j : (S.valᶜ : Finset (Apart i))) → Fin (d j.val.val)) → ℂ,
        ∀ k a b, ψ.amp (joinAt i k (mergeRest i S.val a b)) = u a * V k b := by
  rintro ⟨u,V,hfac⟩
  let Q := cutLift i S.val
  have hi : i ∉ Q := cutLift_excludes i S.val
  have hQ : Q ≠ Finset.univ := fun h => hi (h ▸ Finset.mem_univ i)
  apply hψ Q (cutLift_nonempty i S.property.1) hQ
  let f (a : (j : Q) → Fin (d j.val)) : ℂ :=
    u (fun j => a ⟨j.val.val,(cutLift_mem i S.val j.val).mpr j.property⟩)
  let g (b : (j : (Qᶜ : Finset (Fin n))) → Fin (d j.val)) : ℂ :=
    V (b ⟨i,Finset.mem_compl.mpr hi⟩)
      (fun j => b ⟨j.val.val,Finset.mem_compl.mpr
        (fun hj => (Finset.mem_compl.mp j.property) ((cutLift_mem i S.val j.val).mp hj))⟩)
  refine ⟨f,g,fun z => ?_⟩
  have H := hfac (z i) (restrict S.val (fun j : Apart i => z j.val))
    (restrict S.valᶜ (fun j : Apart i => z j.val))
  rw [mergeRest_restrict,joinAt_roundtrip] at H
  exact H

private theorem right_factor_forbidden (ψ : PureState d) (hψ : Genuine ψ) (i : Fin n)
    (S : Cut (Apart i)) :
    ¬ ∃ v : ((j : (S.valᶜ : Finset (Apart i))) → Fin (d j.val.val)) → ℂ,
      ∃ U : Fin (d i) → ((j : S.val) → Fin (d j.val.val)) → ℂ,
        ∀ k a b, ψ.amp (joinAt i k (mergeRest i S.val a b)) = U k a * v b := by
  rintro ⟨v,U,hfac⟩
  let Q := cutLift i S.valᶜ
  have hi : i ∉ Q := cutLift_excludes i S.valᶜ
  have hQ : Q ≠ Finset.univ := fun h => hi (h ▸ Finset.mem_univ i)
  have hNon : (S.valᶜ : Finset (Apart i)).Nonempty := by
    simpa [Finset.nonempty_iff_ne_empty] using S.property.2
  apply hψ Q (cutLift_nonempty i hNon) hQ
  let f (a : (j : Q) → Fin (d j.val)) : ℂ :=
    v (fun j => a ⟨j.val.val,(cutLift_mem i S.valᶜ j.val).mpr j.property⟩)
  let g (b : (j : (Qᶜ : Finset (Fin n))) → Fin (d j.val)) : ℂ :=
    U (b ⟨i,Finset.mem_compl.mpr hi⟩)
      (fun j => b ⟨j.val.val,Finset.mem_compl.mpr
        (fun hj => (Finset.mem_compl.mp ((cutLift_mem i S.valᶜ j.val).mp hj)) j.property)⟩)
  refine ⟨f,g,fun z => ?_⟩
  have H := hfac (z i) (restrict S.val (fun j : Apart i => z j.val))
    (restrict S.valᶜ (fun j : Apart i => z j.val))
  rw [mergeRest_restrict,joinAt_roundtrip,mul_comm] at H
  exact H

theorem genuine_contractions_dense (ψ : PureState d) (hψ : Genuine ψ) (i : Fin n) :
    Dense {x | rankContractGenuine ψ i x} := by
  classical
  let L (c : Cut (Apart i)) := (j : c.val) → Fin (d j.val.val)
  let R (c : Cut (Apart i)) := (j : (c.valᶜ : Finset (Apart i))) → Fin (d j.val.val)
  let A (c : Cut (Apart i)) (k : Fin (d i)) (a : L c) (b : R c) :=
    ψ.amp (joinAt i k (mergeRest i c.val a b))
  have hd := (generic_contraction_for_all_cuts L R A (left_factor_forbidden ψ hψ i)
    (right_factor_forbidden ψ hψ i)).2
  apply hd.mono
  intro x hx S hprod
  obtain ⟨u,v,h⟩ := hprod
  apply hx S
  intro a b c e
  have h' (y : L S) (z : R S) : contractSlices (A S) x y z = u y * v z := by
    have hh := h (mergeRest i S.val y z)
    have hy : restrict S.val (mergeRest i S.val y z) = y := by
      funext j; simp [restrict,mergeRest,j.property]
    have hz : restrict S.valᶜ (mergeRest i S.val y z) = z := by
      funext j; simp [restrict,mergeRest,Finset.mem_compl.mp j.property]
    rwa [hy,hz] at hh
  rw [h' a c,h' b e,h' a e,h' b c]
  ring

/-- Choose a genuinely entangled contraction inside any neighborhood
provided by the actual high-rank projection geometry. -/
theorem exists_genuine_contraction_in_eventually (ψ : PureState d) (hψ : Genuine ψ)
    (i : Fin n) (x₀ : Fin (d i) → ℂ) {P : (Fin (d i) → ℂ) → Prop}
    (hP : ∀ᶠ x in nhds x₀, P x) :
    ∃ x, rankContractGenuine ψ i x ∧ P x := by
  have h := (genuine_contractions_dense ψ hψ i) x₀
  rw [mem_closure_iff_frequently] at h
  exact (h.and_eventually hP).exists

end SingleCopyGisin
#print axioms SingleCopyGisin.genuine_contractions_dense
#print axioms SingleCopyGisin.exists_genuine_contraction_in_eventually

