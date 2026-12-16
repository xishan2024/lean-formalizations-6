module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Tactic

@[expose] public section

set_option linter.unusedSectionVars false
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

end SingleCopyGisin

namespace SingleCopyGisin.TimeOrdered
open scoped BigOperators

variable {I : Type} [Fintype I] [DecidableEq I]

/-- An order lists every observer once. -/
structure Order (I : Type) [Fintype I] where
  observers : List I
  nodup : observers.Nodup
  complete : ∀ i : I, i ∈ observers

def Order.prefix (o : Order I) (k : ℕ) : Finset I :=
  (o.observers.take k).toFinset

variable {X A : I → Type} [∀ i, Fintype (A i)]

/-- The probability of a specified partial outcome. -/
noncomputable def marg (s : Finset I) (p : Config X → Config A → ℝ) (x : Config X)
    (b : (i : s) → A i) : ℝ := by
  classical
  exact ∑ a, if restrict s a = b then p x a else 0

/-- At fixed hidden variable, the first k outcomes do not depend
on the settings of observers later than those k. -/
def PrefixCausal (o : Order I) (p : Config X → Config A → ℝ) : Prop :=
  ∀ (k : ℕ) (x y : Config X) (b : (i : o.prefix k) → A i),
    restrict (o.prefix k) x = restrict (o.prefix k) y →
      marg (o.prefix k) p x b = marg (o.prefix k) p y b

structure OrderedBox (o : Order I) (X A : I → Type) [∀ i, Fintype (A i)] where
  prob : Config X → Config A → ℝ
  nonneg : ∀ x a, 0 ≤ prob x a
  total : ∀ x, ∑ a : Config A, prob x a = 1
  causal : PrefixCausal o prob

abbrev LeftOrder (c : Cut I) := Order c.val
abbrev RightOrder (c : Cut I) := Order (c.valᶜ : Finset I)

structure OrderedComponent (c : Cut I) (o : LeftOrder c) (t : RightOrder c)
    (X A : I → Type) [∀ i, Fintype (A i)] where
  left : OrderedBox o (fun i : c.val => X i) (fun i : c.val => A i)
  right : OrderedBox t (fun i : (c.valᶜ : Finset I) => X i)
    (fun i : (c.valᶜ : Finset I) => A i)

def OrderedComponent.prob {c : Cut I} {o : LeftOrder c} {t : RightOrder c}
    (q : OrderedComponent c o t X A) (x : Config X) (a : Config A) : ℝ :=
  q.left.prob (restrict c.val x) (restrict c.val a) *
    q.right.prob (restrict c.valᶜ x) (restrict c.valᶜ a)

/-- For a fixed pair of orders, one cut's (possibly subnormalized)
contribution is a finite weighted mixture of ordered products. -/
structure OrderedCutDecomposition (c : Cut I) (o : LeftOrder c) (t : RightOrder c)
    (P : Config X → Config A → ℝ) where
  count : ℕ
  weight : Fin count → ℝ
  weight_nonneg : ∀ k, 0 ≤ weight k
  component : Fin count → OrderedComponent c o t X A
  represents : ∀ x a, P x a = ∑ k, weight k * (component k).prob x a

/-- K₂ with the same weighted cut contribution for every pair of local
orders, as in (A1). Hidden weights and factors may vary with the orders.
The model does not assert nonsignalling of individual factors. -/
structure OrderInvariantK2 (P : Config X → Config A → ℝ) where
  contribution : Cut I → Config X → Config A → ℝ
  mass : Cut I → ℝ
  mass_total : ∑ c, mass c = 1
  ordered : ∀ c (o : LeftOrder c) (t : RightOrder c),
    OrderedCutDecomposition c o t (contribution c)
  ordered_mass : ∀ c o t, ∑ k, (ordered c o t).weight k = mass c
  represents : ∀ x a, P x a = ∑ c, contribution c x a

/-- The finite single-copy projective witness for the larger model class. -/
def HasFiniteOrderInvariantK2Witness {n : ℕ} {d : Fin n → ℕ} (ψ : PureState d) : Prop :=
  ∃ (m : Fin n → ℕ) (_ : ∀ i, 0 < m i)
    (menu : (i : Fin n) → Fin (m i) → Basis (d i)),
    ¬ Nonempty (OrderInvariantK2
      (fun (x : (i : Fin n) → Fin (m i)) (a : Word d) => born ψ (fun i => menu i (x i)) a))


theorem orderInvariant_gisin : ∀ (n : ℕ), 2 ≤ n →
    ∀ (d : Fin n → ℕ) (ψ : PureState d), Genuine ψ ↔ HasFiniteOrderInvariantK2Witness ψ := by
  sorry

end SingleCopyGisin.TimeOrdered

namespace SingleCopyGisin
noncomputable def rankLeafAmplitude {L Z : Type*} [Fintype Z] (M : L → Z → ℂ) (s : Z → ℂ) (l : L) : ℂ :=
  ∑ z, M l z * s z
section LeafParseval
variable {Z L : Type*} [Fintype Z] [Fintype L] [DecidableEq Z]

theorem rankLeafAmplitude_inner (M : L → Z → ℂ) (s u : Z → ℂ)
    (hM : ∀ z w, (∑ l, (star (M l z)) * M l w) = if z = w then 1 else 0) :
    (∑ l, star (rankLeafAmplitude M s l) * rankLeafAmplitude M u l) =
      ∑ z, star (s z) * u z := by
  classical
  calc
    _ = ∑ l : L, ∑ z : Z, ∑ w : Z, (star (s z) * u w) * (star (M l z) * M l w) := by
      apply Finset.sum_congr rfl
      intro l _
      simp only [rankLeafAmplitude, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro z _
      apply Finset.sum_congr rfl
      intro w _
      ring
    _ = ∑ z : Z, ∑ w : Z, (star (s z) * u w) * ∑ l : L, star (M l z) * M l w := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro z _
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro z _
      simp only [hM, mul_ite, mul_one, mul_zero]
      simp
end LeafParseval

open scoped Matrix
variable {k : ℕ}
theorem rank_basis_row_inner (V : Basis k) (a b : Fin k) :
    (∑ z, V.coef a z * star (V.coef b z)) = if a = b then 1 else 0 := by
  classical
  let M : Matrix (Fin k) (Fin k) ℂ := V.coef
  have h : Mᴴ * M = 1 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.one_apply]
    simp only [Matrix.conjTranspose_apply]
    exact V.inner i j
  have hh : M * Mᴴ = 1 := mul_eq_one_comm.mp h
  have hrow := congrArg (fun N : Matrix (Fin k) (Fin k) ℂ => N a b) hh
  simp only [Matrix.mul_apply,Matrix.one_apply,Matrix.conjTranspose_apply] at hrow
  exact hrow
end SingleCopyGisin

namespace SingleCopyGisin.Svetlichny
open scoped BigOperators
noncomputable section
variable {X Y A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]

structure Response (X A : Type) [Fintype A] where
  prob : X → A → ℝ
  nonneg : ∀ x a, 0 ≤ prob x a
  total : ∀ x, ∑ a, prob x a = 1

structure Model (P : X → Y → A → B → ℝ) where
  count : ℕ
  weight : Fin count → ℝ
  nonneg : ∀ k, 0 ≤ weight k
  total : ∑ k, weight k = 1
  left : Fin count → Response X A
  right : Fin count → Response Y B
  decomposes : ∀ x y a b, P x y a b =
    ∑ k, weight k * (left k).prob x a * (right k).prob y b

def Local (P : X → Y → A → B → ℝ) : Prop := Nonempty (Model P)

def coarsen [DecidableEq C] [DecidableEq D] (P : X → Y → A → B → ℝ)
    (f : X → A → C) (g : Y → B → D) (x : X) (y : Y) (c : C) (d : D) : ℝ :=
  ∑ a, ∑ b, if f x a = c ∧ g y b = d then P x y a b else 0
end
end SingleCopyGisin.Svetlichny

namespace SingleCopyGisin.Svetlichny
open scoped BigOperators
noncomputable section
variable {Z A B : Type} [DecidableEq Z] [Fintype A] [Fintype B]
variable {n k : ℕ} {d : Fin n → ℕ} {C : Fin n → Type} [∀ i, Fintype (C i)]

structure Frame (Z A : Type) [DecidableEq Z] [Fintype A] where
  row : A → Z → ℂ
  complete : ∀ i j, (∑ a, star (row a i) * row a j) = if i = j then 1 else 0

def projective (U : Basis k) : Frame (Fin k) (Fin k) where
  row a z := star (U.coef z a)
  complete i j := by simpa only [star_star] using rank_basis_row_inner U i j

theorem Frame.norm_col (M : Frame Z A) (i : Z) : ∑ a, ‖M.row a i‖ ^ 2 = 1 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.sq_norm, Complex.normSq_eq_conj_mul_self,
    Complex.ofReal_one]
  simpa only [Complex.star_def, ite_true] using M.complete i i

def productFrame (M : (i : Fin n) → Frame (Fin (d i)) (C i)) :
    Frame (Word d) (Config C) where
  row a z := ∏ i, (M i).row (a i) (z i)
  complete z w := by
    classical
    simp only [star_prod]
    conv_lhs =>
      arg 2
      ext
      rw [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i (b : C i) => star ((M i).row b (z i)) * (M i).row b (w i))]
    simp_rw [fun i => (M i).complete (z i) (w i)]
    by_cases h : z = w
    · subst w; simp
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      rw [ite_eq_right h]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

abbrev Encoder (d : Fin n → ℕ) := Frame (Fin 2) (Word d)

def compress (V : Encoder d) (M : Frame (Word d) B) : Frame (Fin 2) B where
  row b j := ∑ z, M.row b z * V.row z j
  complete i j :=
    (rankLeafAmplitude_inner M.row (fun z => V.row z i) (fun z => V.row z j)
      M.complete).trans (V.complete i j)

abbrev dims (d : Fin n → ℕ) : Fin (n+1) → ℕ := Fin.cons 2 d

def splitWord (d : Fin n → ℕ) : Fin 2 × Word d ≃ Word (dims d) :=
  Fin.consEquiv (fun i => Fin (dims d i))

def encoded (V : Encoder d) : PureState (dims d) where
  amp z := V.row ((splitWord d).symm z).2 ((splitWord d).symm z).1 / (Real.sqrt 2 : ℂ)
  norm_one := by
    rw [← (splitWord d).sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    rw [Fin.sum_univ_two,← Finset.sum_div,← Finset.sum_div,V.norm_col,V.norm_col]
    norm_num

def pairProb (M : Frame (Fin 2) A) (N : Frame (Fin 2) B) (a : A) (b : B) : ℝ :=
  ‖∑ j, M.row a j * N.row b j‖ ^ 2 / 2
end
end SingleCopyGisin.Svetlichny

namespace SingleCopyGisin.Svetlichny
open scoped Matrix MatrixOrder ComplexOrder BigOperators
noncomputable section
variable {Z A B X Y : Type} [Fintype Z] [DecidableEq Z] [Fintype A] [Fintype B]

structure POVM (Z A : Type) [Fintype Z] [DecidableEq Z] [Fintype A] where
  effect : A → Matrix Z Z ℂ
  pos : ∀ a, (effect a).PosSemidef
  complete : ∑ a, effect a = 1

namespace POVM

def root (M : POVM Z A) (a : A) := CFC.sqrt (M.effect a)

theorem root_gram (M : POVM Z A) (a : A) (z w : Z) :
    ∑ i, star (M.root a i z) * M.root a i w = M.effect a z w := by
  have h : star (M.root a) * M.root a = M.effect a := by
    have hs : IsSelfAdjoint (M.root a) := (CFC.sqrt_nonneg (M.effect a)).isSelfAdjoint
    rw [hs.star_eq]
    exact CFC.sqrt_mul_sqrt_self _ (M.pos a).nonneg
  rw [Matrix.star_eq_conjTranspose] at h
  simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply] using
    congrArg (fun T => T z w) h

def refine (M : POVM Z A) : Frame Z (A × Z) where
  row b := M.root b.1 b.2
  complete i j := by
    rw [Fintype.sum_prod_type]
    simp only [M.root_gram]
    rw [← Matrix.sum_apply, M.complete, Matrix.one_apply]
end POVM
variable {n : ℕ} {d : Fin n → ℕ} {C : Fin n → Type} [∀ i, Fintype (C i)]

abbrev Refined (d : Fin n → ℕ) (C : Fin n → Type) :=
  (i : Fin n) → C i × Fin (d i)

def forget (d : Fin n → ℕ) (b : Refined d C) : Config C := fun i => (b i).1

def jointFrame (M : (i : Fin n) → POVM (Fin (d i)) (C i)) : Frame (Word d) (Refined d C) :=
  productFrame (fun i => (M i).refine)


variable {T : Fin n → Type}

def experiment [DecidableEq A] [∀ i, DecidableEq (C i)]
    (V : Encoder d) (M : X → POVM (Fin 2) A)
    (N : (i : Fin n) → T i → POVM (Fin (d i)) (C i)) :
    X → Config T → A → Config C → ℝ :=
  coarsen (fun x y => pairProb (M x).refine
    (compress V (jointFrame (fun i => N i (y i))))) (fun _ => Prod.fst) (fun _ => forget d)

def FrameLocal (V : Encoder d) : Prop :=
  ∀ (X : Type) [Fintype X] (T : Fin n → Type) [∀ i, Fintype (T i)]
    (A : Type) [Fintype A] (C : Fin n → Type) [∀ i, Fintype (C i)]
    (M : X → Frame (Fin 2) A) (N : (i : Fin n) → T i → Frame (Fin (d i)) (C i)),
    Local (fun x (y : Config T) => pairProb (M x) (compress V (productFrame (fun i => N i (y i)))))

def POVMLocal (V : Encoder d) : Prop :=
  ∀ (X : Type) [Fintype X] (T : Fin n → Type) [∀ i, Fintype (T i)]
    (A : Type) [Fintype A] [DecidableEq A] (C : Fin n → Type) [∀ i, Fintype (C i)]
    [∀ i, DecidableEq (C i)] (M : X → POVM (Fin 2) A)
    (N : (i : Fin n) → T i → POVM (Fin (d i)) (C i)), Local (experiment V M N)

abbrev triple (d : ℕ) := fun _ : Fin 3 => d
abbrev qubits (k : ℕ) := fun _ : Fin k => 2

theorem single_copy_svetlichny_counterexample :
    ∃ d : ℕ, 2 ≤ d ∧ ∃ V : Encoder (triple d), Genuine (encoded V) ∧ POVMLocal V := by
  sorry

end
end SingleCopyGisin.Svetlichny
