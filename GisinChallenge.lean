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

def HasFiniteNS2Witness {n : ℕ} {d : Fin n → ℕ} (ψ : PureState d) : Prop :=
  ∃ (m : Fin n → ℕ) (_ : ∀ i, 0 < m i)
    (menu : (i : Fin n) → Fin (m i) → Basis (d i)),
    ¬ Nonempty (NS2 (fun (x : (i : Fin n) → Fin (m i)) (a : Word d) =>
      born ψ (fun i => menu i (x i)) a))

def SingleCopyGisinStatement : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (d : Fin n → ℕ) (ψ : PureState d),
    Genuine ψ ↔ HasFiniteNS2Witness ψ

theorem original_gisin : SingleCopyGisinStatement := by
  sorry

end SingleCopyGisin
