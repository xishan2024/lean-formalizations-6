module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Tactic

@[expose] public section

set_option linter.unusedSectionVars false
open scoped BigOperators
namespace SingleCopyGisin

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev Config (X : ι → Type*) := (i : ι) → X i
def restrict {X : ι → Type*} (s : Finset ι) (x : Config X) : (i : s) → X i := fun i => x i
def Proper (s : Finset ι) : Prop := s.Nonempty ∧ s ≠ Finset.univ
abbrev Cut (ι : Type*) [Fintype ι] [DecidableEq ι] := {s : Finset ι // Proper s}
noncomputable instance : Fintype (Cut ι) := Fintype.ofFinite _

def NoSignalling {X A : ι → Type*} [∀ i, Fintype (A i)]
    (p : Config X → Config A → ℝ) : Prop := by
  classical
  exact ∀ (s : Finset ι) (x y : Config X) (b : (i : s) → A i),
    restrict s x = restrict s y →
    (∑ a : Config A, if restrict s a = b then p x a else 0) =
      (∑ a : Config A, if restrict s a = b then p y a else 0)

structure Box (X A : ι → Type*) [∀ i, Fintype (A i)] where
  prob : Config X → Config A → ℝ
  nonneg : ∀ x a, 0 ≤ prob x a
  total : ∀ x, ∑ a : Config A, prob x a = 1
  noSignalling : NoSignalling prob

structure Component (X A : ι → Type*) [∀ i, Fintype (A i)] (c : Cut ι) where
  left : Box (fun i : c.val => X i) (fun i : c.val => A i)
  right : Box (fun i : (c.valᶜ : Finset ι) => X i) (fun i : (c.valᶜ : Finset ι) => A i)

def Component.prob {X A : ι → Type*} [∀ i, Fintype (A i)] {c : Cut ι}
    (q : Component X A c) (x : Config X) (a : Config A) : ℝ :=
  q.left.prob (restrict c.val x) (restrict c.val a) *
    q.right.prob (restrict c.valᶜ x) (restrict c.valᶜ a)

structure NS2 {X A : ι → Type*} [∀ i, Fintype (A i)]
    (p : Config X → Config A → ℝ) where
  count : ℕ
  cut : Fin count → Cut ι
  weight : Fin count → ℝ
  weight_nonneg : ∀ k, 0 ≤ weight k
  weight_total : ∑ k, weight k = 1
  box : ∀ k, Component X A (cut k)
  decomposes : ∀ x a, p x a = ∑ k, weight k * (box k).prob x a

section Group
variable {X A : ι → Type*} [∀ i, Fintype (A i)] {p : Config X → Config A → ℝ}

noncomputable def NS2.cutWeight (h : NS2 p) (c : Cut ι) (x : Config X) (a : Config A) : ℝ := by
  classical
  exact ∑ k, if h.cut k = c then h.weight k * (h.box k).prob x a else 0

theorem NS2.cutWeight_nonneg (h : NS2 p) (c : Cut ι) (x : Config X) (a : Config A) :
    0 ≤ h.cutWeight c x a := by
  classical
  unfold NS2.cutWeight
  apply Finset.sum_nonneg
  intro k _
  split
  · exact mul_nonneg (h.weight_nonneg k)
      (mul_nonneg ((h.box k).left.nonneg _ _) ((h.box k).right.nonneg _ _))
  · exact le_rfl

theorem NS2.sum_cutWeight (h : NS2 p) (x : Config X) (a : Config A) :
    p x a = ∑ c : Cut ι, h.cutWeight c x a := by
  classical
  rw [h.decomposes]
  unfold NS2.cutWeight
  rw [Finset.sum_comm]
  simp

theorem NS2.cutWeight_le (h : NS2 p) (c : Cut ι) (x : Config X) (a : Config A) :
    h.cutWeight c x a ≤ p x a := by
  classical
  rw [h.sum_cutWeight]
  exact Finset.single_le_sum (fun c' _ => h.cutWeight_nonneg c' x a) (Finset.mem_univ c)
end Group

def Splits (S T : Finset ι) : Prop := (∃ i ∈ T, i ∈ S) ∧ ∃ i ∈ T, i ∉ S

def Separates (S : Finset ι) (a b : ι) : Prop :=
  (a ∈ S ∧ b ∉ S) ∨ (a ∉ S ∧ b ∈ S)

theorem splits_insert_iff {S T : Finset ι} {a b : ι} (ha : a ∈ T) :
    Splits S (insert b T) ↔ Splits S T ∨ Separates S a b := by
  classical
  by_cases hA : a ∈ S <;> by_cases hB : b ∈ S
  · simp only [Splits, Separates, Finset.mem_insert, hA, hB, not_true_eq_false,
      and_false, false_and, or_false]
    constructor
    · rintro ⟨_, j, rfl | hj, hjs⟩
      · exact (hjs hB).elim
      · exact ⟨⟨a, ha, hA⟩, j, hj, hjs⟩
    · rintro ⟨⟨i, hi, his⟩, j, hj, hjs⟩
      exact ⟨⟨i, Or.inr hi, his⟩, j, Or.inr hj, hjs⟩
  · have hh : Splits S (insert b T) :=
      ⟨⟨a, Finset.mem_insert_of_mem ha, hA⟩, b, Finset.mem_insert_self _ _, hB⟩
    simp [Separates, hA, hB, hh]
  · have hh : Splits S (insert b T) :=
      ⟨⟨b, Finset.mem_insert_self _ _, hB⟩, a, Finset.mem_insert_of_mem ha, hA⟩
    simp [Separates, hA, hB, hh]
  · simp only [Splits, Separates, Finset.mem_insert, hA, hB, not_false_eq_true,
      false_and, and_false, or_false]
    constructor
    · rintro ⟨⟨i, rfl | hi, his⟩, _⟩
      · exact (hB his).elim
      · exact ⟨⟨i, hi, his⟩, a, ha, hA⟩
    · rintro ⟨⟨i, hi, his⟩, j, hj, hjs⟩
      exact ⟨⟨i, Or.inr hi, his⟩, j, Or.inr hj, hjs⟩

omit [DecidableEq ι] in
theorem splits_univ {S : Finset ι} (hS : Proper S) : Splits S Finset.univ := by
  classical
  obtain ⟨a, ha⟩ := hS.1
  have hex : ∃ b, b ∉ S := by
    by_contra! h
    exact hS.2 (Finset.eq_univ_of_forall h)
  obtain ⟨b, hb⟩ := hex
  exact ⟨⟨a, Finset.mem_univ _, ha⟩, b, Finset.mem_univ _, hb⟩

theorem no_common_positive_event {p : ℝ} (q : Cut ι → ℝ)
    (hsum : p = ∑ c, q c) (hp : 0 < p)
    (hz : ∀ c : Cut ι, Splits c.val Finset.univ → q c = 0) : False := by
  have hq : ∀ c, q c = 0 := fun c => hz c (splits_univ c.property)
  simp [hq] at hsum
  exact (ne_of_gt hp) hsum

theorem elimination_from_step (Good : Finset ι → Prop)
    (seed : ∃ T, Good T) (terminal : ¬ Good Finset.univ)
    (step : ∀ T, Good T → T ≠ Finset.univ → ∃ b ∉ T, Good (insert b T)) : False := by
  classical
  suffices h : ∀ m (T : Finset ι), Fintype.card ι - T.card = m → Good T → False by
    obtain ⟨T, hT⟩ := seed
    exact h _ T rfl hT
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro T hcard hT
    by_cases hall : T = Finset.univ
    · exact terminal (hall ▸ hT)
    · obtain ⟨b, hb, next⟩ := step T hT hall
      have hlt : T.card < Fintype.card ι := by
        simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hall)
      have hdec : Fintype.card ι - (insert b T).card < m := by
        rw [Finset.card_insert_of_notMem hb]
        omega
      exact ih _ hdec _ rfl next

theorem extend_zero_cut_table {T : Finset ι} {a b : ι}
    (ha : a ∈ T) (old new : Cut ι → ℝ)
    (oldZero : ∀ c : Cut ι, Splits c.val T → old c = 0)
    (nonneg : ∀ c, 0 ≤ new c) (minimum : ∀ c, new c ≤ old c)
    (localZero : ∀ c : Cut ι, Separates c.val a b → new c = 0) :
    ∀ c : Cut ι, Splits c.val (insert b T) → new c = 0 := by
  intro c hc
  rcases (splits_insert_iff ha).mp hc with hold | hsep
  · exact le_antisymm ((oldZero c hold) ▸ minimum c) (nonneg c)
  · exact localZero c hsep

theorem commonTableOrFiniteObstruction {I J : Type*}
    (C : J → Set (I → Set.Icc (0 : ℝ) 1)) (hclosed : ∀ j, IsClosed (C j))
    (hno : ¬ ∃ f, ∀ j, f ∈ C j) :
    ∃ s : Finset J, ¬ ∃ f, ∀ j ∈ s, f ∈ C j := by
  classical
  by_contra! hf
  have h := isCompact_univ.inter_iInter_nonempty C hclosed
    (by simpa only [Set.univ_inter, Set.nonempty_def, Set.mem_iInter] using hf)
  exact hno (by simpa only [Set.univ_inter, Set.nonempty_def, Set.mem_iInter] using h)

variable {n : ℕ}
abbrev Word (d : Fin n → ℕ) := (i : Fin n) → Fin (d i)
structure PureState (d : Fin n → ℕ) where
  amp : Word d → ℂ
  norm_one : ∑ v, ‖amp v‖ ^ 2 = 1

def ProductAcross {d : Fin n → ℕ} (ψ : PureState d) (S : Finset (Fin n)) : Prop :=
  ∃ (u : ((i : S) → Fin (d i)) → ℂ)
    (v : ((i : (Sᶜ : Finset (Fin n))) → Fin (d i)) → ℂ),
    ∀ a, ψ.amp a = u (fun i => a i) * v (fun i => a i)

def Genuine {d : Fin n → ℕ} (ψ : PureState d) : Prop :=
  ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ → ¬ ProductAcross ψ S

structure Basis (k : ℕ) where
  coef : Fin k → Fin k → ℂ
  inner : ∀ a b, (∑ z, star (coef z a) * coef z b) = if a = b then 1 else 0

noncomputable def born {d : Fin n → ℕ} (ψ : PureState d)
    (U : (i : Fin n) → Basis (d i)) (a : Word d) : ℝ :=
  ‖∑ z : Word d, (∏ i : Fin n, star ((U i).coef (z i) (a i))) * ψ.amp z‖ ^ 2

theorem born_nonneg {d : Fin n → ℕ} (ψ : PureState d)
    (U : (i : Fin n) → Basis (d i)) (a : Word d) : 0 ≤ born ψ U a := sq_nonneg _

def HasFiniteNS2Witness {n : ℕ} {d : Fin n → ℕ} (ψ : PureState d) : Prop :=
  ∃ (m : Fin n → ℕ) (_ : ∀ i, 0 < m i)
    (menu : (i : Fin n) → Fin (m i) → Basis (d i)),
    ¬ Nonempty (NS2 (fun (x : (i : Fin n) → Fin (m i)) (a : Word d) =>
      born ψ (fun i => menu i (x i)) a))

def SingleCopyGisinStatement : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (d : Fin n → ℕ) (ψ : PureState d),
    Genuine ψ ↔ HasFiniteNS2Witness ψ

structure BinarySlice where
  p00 : ℝ
  p01 : ℝ
  p10 : ℝ
  p11 : ℝ
  nonneg01 : 0 ≤ p01
  nonneg10 : 0 ≤ p10

def BinarySlice.left (H : BinarySlice) : ℝ := H.p00 + H.p01
def BinarySlice.right (H : BinarySlice) : ℝ := H.p00 + H.p10

theorem BinarySlice.mismatch_bound (H : BinarySlice) :
    |H.left - H.right| ≤ H.p01 + H.p10 := by
  rw [abs_le]
  unfold BinarySlice.left BinarySlice.right
  constructor <;> linarith [H.nonneg01, H.nonneg10]

theorem BinarySlice.right_le_left_of_zero (H : BinarySlice) (h : H.p10 = 0) :
    H.right ≤ H.left := by
  unfold BinarySlice.left BinarySlice.right
  linarith [H.nonneg01]

theorem BinarySlice.marginals_eq_of_zero (H : BinarySlice)
    (h01 : H.p01 = 0) (h10 : H.p10 = 0) : H.left = H.right := by
  simp [BinarySlice.left, BinarySlice.right, h01, h10]

theorem minimum_from_backward_orbit {R : Type*} (h : R → ℝ) (back : R → R)
    (monotoneStep : ∀ y, h (back y) ≤ h y) (y : R) (m : ℝ)
    (limit : Filter.Tendsto (fun k : ℕ => h ((back^[k]) y)) Filter.atTop (nhds m)) :
    m ≤ h y := by
  have hb : ∀ k : ℕ, h ((back^[k]) y) ≤ h y := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (monotoneStep _).trans ih
  exact le_of_tendsto' limit hb

/-- Probability part of (3): for a deterministic hidden-variable strategy
selecting both outputs, the two complementary leaf classes exhaust its
contribution.  Pointwise terms outside the overlap only add mass. -/
theorem overlap_le_cross_mass {L : Type*} [Fintype L] (E F : L → Prop)
    [DecidablePred E] [DecidablePred F] (w q : L → ℝ)
    (hw : ∀ k, 0 ≤ w k) (hq : ∀ k, 0 ≤ q k) (hunit : ∀ k, q k ≤ 1) :
    (∑ k : L, if E k ∧ F k then w k else 0) ≤
      (∑ k : L, ((if E k then w k * q k else 0) +
        (if F k then w k * (1 - q k) else 0))) := by
  classical
  apply Finset.sum_le_sum
  intro k _
  by_cases he : E k <;> by_cases hf : F k
  · simp [he, hf]
    ring_nf
    exact le_rfl
  · simp [he, hf, mul_nonneg (hw k) (hq k)]
  · simp [he, hf, mul_nonneg (hw k) (sub_nonneg.mpr (hunit k))]
  · simp [he, hf]

#print axioms NS2.cutWeight_le
#print axioms extend_zero_cut_table
#print axioms commonTableOrFiniteObstruction
#print axioms minimum_from_backward_orbit
#print axioms overlap_le_cross_mass
end SingleCopyGisin
