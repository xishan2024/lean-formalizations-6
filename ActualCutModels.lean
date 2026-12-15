module

public import SingleCopyGisin
public import FiniteModels

@[expose] public section

namespace SingleCopyGisin
open scoped BigOperators

section ObservableCoordinates
variable {I : Type} [Fintype I] [DecidableEq I]
variable (X A : I → Type) [∀ i, Fintype (X i)] [∀ i, Fintype (A i)]

abbrev TableCoord := Config X × Config A

/-- An equal-setting restriction specifies precisely one NS equality. -/
structure MarginalTest where
  group : Finset I
  left : Config X
  right : Config X
  agrees : restrict group left = restrict group right
  result : (i : group) → A i

noncomputable def MarginalTest.keep (j : MarginalTest X A) (a : Config A) : Bool := by
  classical
  exact decide (restrict j.group a = j.result)

def NormalizedNSFamily : Set (TableCoord X A → ℝ) :=
  {p | (∀ x a, p (x,a) ∈ Set.Icc (0:ℝ) 1) ∧
    (∀ x, ∑ a, p (x,a) = 1) ∧ NoSignalling (fun x a => p (x,a))}

theorem normalized_family_isCompact : IsCompact (NormalizedNSFamily X A) := by
  classical
  let B := {p : TableCoord X A → ℝ | (∀ x a, p (x,a) ∈ Set.Icc (0:ℝ) 1) ∧
    (∀ x, ∑ a, p (x,a) = 1) ∧ ∀ j : MarginalTest X A,
      (∑ a, if j.keep X A a then p (j.left,a) else 0) =
        ∑ a, if j.keep X A a then p (j.right,a) else 0}
  have hB : IsCompact B := FiniteModels.compact_normalized_marginal_tables
    (MarginalTest.left (X := X) (A := A)) (MarginalTest.right (X := X) (A := A))
    (MarginalTest.keep X A) (MarginalTest.keep X A)
  have hEq : NormalizedNSFamily X A = B := by
    ext p
    simp only [NormalizedNSFamily, B, Set.mem_setOf_eq]
    constructor
    · rintro ⟨hB,hN,hn⟩
      refine ⟨hB,hN,fun j => ?_⟩
      simpa [MarginalTest.keep] using hn j.group j.left j.right j.result j.agrees
    · rintro ⟨hB,hN,hn⟩
      refine ⟨hB,hN,fun s x y a h => ?_⟩
      simpa [MarginalTest.keep] using hn ⟨s,x,y,h,a⟩
  rw [hEq]
  exact hB

omit [∀ i, Fintype (X i)] in
theorem box_coordinates_mem (q : Box X A) :
    (fun p : TableCoord X A => q.prob p.1 p.2) ∈ NormalizedNSFamily X A := by
  refine ⟨?_, q.total, q.noSignalling⟩
  intro x a
  refine ⟨q.nonneg x a, ?_⟩
  rw [← q.total x]
  exact Finset.single_le_sum (fun b _ => q.nonneg x b) (Finset.mem_univ a)

omit [∀ i, Fintype (X i)] in
def box_of_coordinates (p : TableCoord X A → ℝ) (h : p ∈ NormalizedNSFamily X A) :
    Box X A :=
  ⟨fun x a => p (x,a), fun x a => (h.1 x a).1, h.2.1, h.2.2⟩

/-- The actual finite-view cut tables, as used by the NS₂ definition. -/
def CutGenerator (c : Cut I) : Set (TableCoord X A → ℝ) :=
  Set.range (fun q : Component X A c => fun p => q.prob p.1 p.2)

theorem cut_generator_isCompact (c : Cut I) : IsCompact (CutGenerator X A c) := by
  let lx := fun i : c.val => X i
  let la := fun i : c.val => A i
  let rx := fun i : (c.valᶜ : Finset I) => X i
  let ra := fun i : (c.valᶜ : Finset I) => A i
  let l : (TableCoord lx la → ℝ) → TableCoord X A → ℝ :=
    fun q p => q (restrict c.val p.1, restrict c.val p.2)
  let r : (TableCoord rx ra → ℝ) → TableCoord X A → ℝ :=
    fun q p => q (restrict c.valᶜ p.1, restrict c.valᶜ p.2)
  have hl : Continuous l := continuous_pi (fun _ => continuous_apply _)
  have hr : Continuous r := continuous_pi (fun _ => continuous_apply _)
  have h := FiniteModels.compact_cut_product
    (NormalizedNSFamily lx la) (NormalizedNSFamily rx ra)
    (normalized_family_isCompact lx la) (normalized_family_isCompact rx ra) l r hl hr
  have he : CutGenerator X A c =
      (fun q => fun i => l q.1 i*r q.2 i) '' (NormalizedNSFamily lx la ×ˢ NormalizedNSFamily rx ra) := by
    ext p
    constructor
    · rintro ⟨q,rfl⟩
      exact ⟨(fun i => q.left.prob i.1 i.2,fun i => q.right.prob i.1 i.2),
        ⟨box_coordinates_mem lx la q.left,box_coordinates_mem rx ra q.right⟩,rfl⟩
    · rintro ⟨⟨ql,qr⟩,⟨hql,hqr⟩,rfl⟩
      exact ⟨⟨box_of_coordinates lx la ql hql,box_of_coordinates rx ra qr hqr⟩,rfl⟩
  rw [he]
  exact h

#print axioms normalized_family_isCompact
#print axioms cut_generator_isCompact
end ObservableCoordinates

section ClosedNS2
variable {I : Type} [Fintype I] [DecidableEq I]
variable (X A : I → Type) [∀ i, Fintype (X i)] [∀ i, Fintype (A i)]

theorem mem_convexHull_iff_ns2 (p : TableCoord X A → ℝ) :
    p ∈ convexHull ℝ (⋃ c, CutGenerator X A c) ↔
      Nonempty (NS2 (fun x a => p (x,a))) := by
  classical
  constructor
  · intro hp
    obtain ⟨J, hJ, z, w, hz, _, hw, hsum, hpw⟩ := eq_pos_convex_span_of_mem_convexHull hp
    letI := hJ
    have hz' (j : J) : ∃ (c : Cut I) (q : Component X A c),
        (fun t : TableCoord X A => q.prob t.1 t.2) = z j := by
      obtain ⟨c, hc⟩ := Set.mem_iUnion.mp (hz (Set.mem_range_self j))
      obtain ⟨q, hq⟩ := hc
      exact ⟨c,q,hq⟩
    choose cs qs hqs using hz'
    let e := Fintype.equivFin J
    refine ⟨{
      count := Fintype.card J
      cut := cs ∘ e.symm
      weight := w ∘ e.symm
      weight_nonneg := fun j => (hw _).le
      weight_total := ?_
      box := fun j => qs (e.symm j)
      decomposes := ?_ }⟩
    · simpa [Function.comp_def, e.symm.sum_comp] using hsum
    · intro x a
      have h := congrFun hpw (x,a)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
      rw [← h, ← e.symm.sum_comp (fun j => w j * z j (x,a))]
      apply Finset.sum_congr rfl
      intro j _
      rw [← hqs (e.symm j)]
      rfl
  · rintro ⟨m⟩
    have h := (convex_convexHull ℝ (⋃ c, CutGenerator X A c)).sum_mem
      (t := Finset.univ) (w := m.weight)
      (z := fun j t => (m.box j).prob t.1 t.2)
      (fun j _ => m.weight_nonneg j) m.weight_total
      (fun j _ => subset_convexHull ℝ _
        (Set.mem_iUnion.mpr ⟨m.cut j, Set.mem_range_self (m.box j)⟩))
    have he : p = ∑ j, m.weight j • (fun t : TableCoord X A => (m.box j).prob t.1 t.2) := by
      funext t
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact m.decomposes t.1 t.2
    exact he.symm ▸ h

theorem compact_ns2_tables :
    IsCompact {p : TableCoord X A → ℝ | Nonempty (NS2 (fun x a => p (x,a)))} := by
  have h : {p : TableCoord X A → ℝ | Nonempty (NS2 (fun x a => p (x,a)))} =
      convexHull ℝ (⋃ c, CutGenerator X A c) := by
    ext p
    exact (mem_convexHull_iff_ns2 X A p).symm
  rw [h]
  exact FiniteModels.compact_finite_cut_mixtures _ (cut_generator_isCompact X A)

#print axioms compact_ns2_tables
end ClosedNS2


section InductiveRemainder
variable {I : Type} [Fintype I] [DecidableEq I]
variable (X A : I → Type) [∀ i, Fintype (X i)] [∀ i, Fintype (A i)]

/-- If all errors can be compressed into a subensemble of arbitrarily
small probability, the conditioned table itself is in the exact finite NS₂ set. -/
theorem ns2_of_vanishing_conditioned_remainder (p : TableCoord X A → ℝ)
    (h : ∀ n : ℕ, ∃ (q e : TableCoord X A → ℝ) (w : ℝ),
      Nonempty (NS2 (fun x a => q (x,a))) ∧
      0 ≤ w ∧ w ≤ 1/((n : ℝ)+1) ∧
      (∀ t, q t ∈ Set.Icc (0:ℝ) 1) ∧
      (∀ t, e t ∈ Set.Icc (0:ℝ) 1) ∧
      (∀ t, p t = (1-w)*q t+w*e t)) :
    Nonempty (NS2 (fun x a => p (x,a))) := by
  apply FiniteModels.mem_closed_of_arbitrarily_small_remainder _
    (compact_ns2_tables X A).isClosed
  intro n
  obtain ⟨q,e,w,hq,hw,hε,hQ,hE,hdecomp⟩ := h n
  exact ⟨q,hq,fun t => (FiniteModels.mixture_remainder_bound p q e w hw hQ hE hdecomp t).trans hε⟩

#print axioms ns2_of_vanishing_conditioned_remainder
end InductiveRemainder

end SingleCopyGisin
