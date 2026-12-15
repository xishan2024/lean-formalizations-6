module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Tactic

@[expose] public section

set_option linter.unusedSectionVars false
open scoped BigOperators
namespace SingleCopyGisin

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev Config (X : ι → Type*) := (i : ι) → X i
def restrict {X : ι → Type*} (s : Finset ι) (x : Config X) : (i : s) → X i := fun i => x i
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

end SingleCopyGisin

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

def mass (M : Frame (Fin 2) A) (a : A) : ℝ := (∑ j, ‖M.row a j‖ ^ 2) / 2

theorem mass_nonneg (M : Frame (Fin 2) A) (a : A) : 0 ≤ mass M a := by
  unfold mass
  positivity

theorem mass_total (M : Frame (Fin 2) A) : ∑ a, mass M a = 1 := by
  unfold mass
  rw [← Finset.sum_div, Finset.sum_comm]
  simp only [M.norm_col]
  norm_num

theorem schmidt_half (U : Basis 2) (N : Frame (Fin 2) B) (a : Fin 2) :
    ∑ b, pairProb (projective U) N a b = 1/2 := by
  sorry

theorem born_encoded (V : Encoder d) (U : (i : Fin (n+1)) → Basis (dims d i))
    (a : Fin 2) (b : Word d) :
    born (encoded V) U (splitWord d (a,b)) =
      pairProb (projective (U 0))
        (compress V (productFrame (d := d) (fun i => projective (U i.succ)))) a b := by
  sorry

abbrev Vec := Fin 3 → ℝ
def dot (t v : Vec) := ∑ i, t i * v i
def distSq (t v : Vec) := ∑ i, (t i - v i)^2
def kernel (t v : Vec) := 1 + dot t v

structure Ensemble (A : Type) [Fintype A] where
  p : A → ℝ
  t : A → Vec
  nonneg : ∀ a, 0 ≤ p a
  total : ∑ a, p a = 1
  unit : ∀ a, dot (t a) (t a) = 1
  mean : ∀ i, ∑ a, p a * t a i = 0

def raw (u : Fin 2 → ℂ) : Vec :=
  ![(star (u 0) * u 1).re, (star (u 0) * u 1).im, (‖u 0‖^2 - ‖u 1‖^2)/2]

def halfSq (x : ℝ) := (max x 0)^2 / 2
def step (a b t : ℝ) := halfSq (b+t) - halfSq (a+t)

def radius : ℝ := 1/10^5
def displacement : ℝ := 2/2^400
def sizeBound : ℝ := 10^14

def compatible (z w : Vec) := -(1/2 : ℝ) ≤ dot z w

end
end SingleCopyGisin.Svetlichny

namespace SingleCopyGisin.Svetlichny

open scoped BigOperators
noncomputable section

variable {A B : Type} [Fintype A] [Fintype B]

theorem raw_sq (M : Frame (Fin 2) A) (a : A) :
    dot (raw (M.row a)) (raw (M.row a)) = mass M a ^ 2 := by
  simp [dot, Fin.sum_univ_three, raw, mass, Fin.sum_univ_two, Complex.sq_norm,
    Complex.normSq_apply]
  ring

def direction (M : Frame (Fin 2) A) (a : A) : Vec :=
  if mass M a = 0 then ![0,0,1] else fun i => raw (M.row a) i / mass M a

theorem direction_unit (M : Frame (Fin 2) A) (a : A) :
    dot (direction M a) (direction M a) = 1 := by
  unfold direction
  split
  · simp [dot, Fin.sum_univ_three]
  · rename_i h
    simp only [dot, div_mul_div_comm]
    rw [← Finset.sum_div, ← pow_two,div_eq_iff (pow_ne_zero 2 h),one_mul]
    exact raw_sq M a

theorem mass_direction (M : Frame (Fin 2) A) (a : A) (i : Fin 3) :
    mass M a * direction M a i = raw (M.row a) i := by
  unfold direction
  split
  · rename_i h
    have H := raw_sq M a
    rw [h,zero_pow (by decide : 2 ≠ 0)] at H
    have hi : raw (M.row a) i * raw (M.row a) i ≤ dot (raw (M.row a)) (raw (M.row a)) :=
      Finset.single_le_sum (f := fun j => raw (M.row a) j * raw (M.row a) j)
        (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
    rw [h,zero_mul]
    nlinarith
  · rename_i h
    exact mul_div_cancel₀ _ h

theorem direction_mean (M : Frame (Fin 2) A) (i : Fin 3) :
    ∑ a, mass M a * direction M a i = 0 := by
  simp_rw [mass_direction]
  have h : ∑ a, star (M.row a 0) * M.row a 1 = 0 := by simpa using M.complete 0 1
  fin_cases i
  · simpa [raw,Complex.re_sum] using congrArg Complex.re h
  · simpa [raw,Complex.im_sum] using congrArg Complex.im h
  · change (∑ a, (‖M.row a 0‖^2 - ‖M.row a 1‖^2)/2) = 0
    rw [← Finset.sum_div, Finset.sum_sub_distrib,M.norm_col,M.norm_col]
    norm_num

def bloch (M : Frame (Fin 2) A) : Ensemble A :=
  ⟨mass M,direction M,mass_nonneg M,mass_total M,direction_unit M,direction_mean M⟩

def transposeDir (t : Vec) : Vec := ![t 0, -t 1, t 2]

def transposeBloch (M : Frame (Fin 2) A) : Ensemble A where
  p := mass M
  t a := transposeDir (direction M a)
  nonneg := mass_nonneg M
  total := mass_total M
  unit a := by simpa [dot,Fin.sum_univ_three,transposeDir] using direction_unit M a
  mean i := by fin_cases i <;> simp [transposeDir,direction_mean,Finset.sum_neg_distrib]

theorem born_bloch (M : Frame (Fin 2) A) (N : Frame (Fin 2) B) (a : A) (b : B) :
    pairProb M N a b =
      (bloch M).p a * (transposeBloch N).p b *
        kernel ((bloch M).t a) ((transposeBloch N).t b) := by
  sorry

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

theorem joint_effect [∀ i, DecidableEq (C i)]
    (M : (i : Fin n) → POVM (Fin (d i)) (C i)) (b : Config C) (z w : Word d) :
    (∑ u : Refined d C, if forget d u = b then
      star ((jointFrame M).row u z) * (jointFrame M).row u w else 0) =
    ∏ i, (M i).effect (b i) (z i) (w i) := by
  sorry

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

theorem FrameLocal.povm {V : Encoder d} (h : FrameLocal V) : POVMLocal V := by
  sorry

theorem FrameLocal.basis {V : Encoder d} (h : FrameLocal V)
    [Fintype X] [∀ i, Fintype (T i)]
    (M : X → Basis 2) (N : (i : Fin n) → T i → Basis (d i)) :
    Local (fun x (y : Config T) a b =>
      born (encoded V) (Fin.cons (α := fun i => Basis (dims d i)) (M x)
        (fun i => N i (y i))) (splitWord d (a,b))) := by
  sorry

end
end SingleCopyGisin.Svetlichny

namespace SingleCopyGisin.Svetlichny

open scoped BigOperators Topology
open Filter
noncomputable section

variable {n : ℕ} {d : Fin n → ℕ}

theorem dense_genuine (hd : ∀ i, 2 ≤ d i) (U : Set (Word d → Fin 2 → ℂ)) (hU : IsOpen U)
    (V : Encoder d) (hV : V.row ∈ U) : ∃ W : Encoder d, W.row ∈ U ∧ Genuine (encoded W) := by
  sorry

end
end SingleCopyGisin.Svetlichny

namespace SingleCopyGisin.Svetlichny
open scoped BigOperators
noncomputable section

variable {X Y A B L : Type} [Fintype A] [Fintype B] [Fintype L]

abbrev Table (X Y A B : Type) := X → Y → A → B → ℝ

variable {P Q : Table X Y A B}

end
end SingleCopyGisin.Svetlichny

namespace SingleCopyGisin.Svetlichny

open scoped BigOperators
noncomputable section

variable {X Y A B : Type} [Fintype A] [Fintype B]

def fill (R : Response X A) (f : X → A → ℝ) (x : X) (a : A) : ℝ :=
  f x a + (1 - ∑ i, f x i) * R.prob x a

structure Pad (B : Type) [Fintype B] where
  D : B → ℝ
  h : B → ℝ
  nonneg : ∀ b, 0 ≤ D b
  h_nonneg : ∀ b, 0 ≤ h b
  h_total : ∑ b, h b = 1

namespace Pad

def c (P : Pad B) := ∑ b, P.D b
def W (P : Pad B) (b : B) := P.D b + P.c * P.h b
def extend (P : Pad B) (g : Y → B → ℝ) (y : Y) (b : B) :=
  g y b + (P.c - ∑ u, g y u) * P.h b

def complete (P : Pad B) (R : Response X A) (f : X → A → ℝ) (g : Y → B → ℝ) :
    Table X Y A B := fun x y a b =>
  fill R f x a * P.extend g y b + R.prob x a * (P.W b - P.extend g y b)

end Pad

end
end SingleCopyGisin.Svetlichny

namespace SingleCopyGisin.Svetlichny
open scoped BigOperators
noncomputable section

variable {X Y A B I : Type} [Fintype A] [Fintype B] [Fintype I]

structure Correction (X Y A B : Type) [Fintype A] [Fintype B] where
  f : X → A → ℝ
  g : Y → B → ℝ
  R : Response X A
  D : B → ℝ
  mean : ∀ x, ∑ a, f x a = 0
  norm : ∀ x, ∑ a, max (f x a) 0 ≤ 1
  integral : ∀ y, ∑ b, g y b = 0
  bound : ∀ y b, |g y b| ≤ D b
  nonneg : ∀ b, 0 ≤ D b

namespace Correction

def pos (H : Correction X Y A B) (x : X) (a : A) := max (H.f x a) 0
def neg (H : Correction X Y A B) (x : X) (a : A) := max (-H.f x a) 0

def reserve (H : Correction X Y A B) (x : X) (a : A) (b : B) :=
  (fill H.R H.pos x a + fill H.R H.neg x a) * H.D b

end Correction

end
end SingleCopyGisin.Svetlichny

namespace SingleCopyGisin.Svetlichny
noncomputable section

theorem step_lipschitz {a b : ℝ} (hab : a ≤ b) (s t : ℝ) :
    |step a b t - step a b s| ≤ (b-a)*|t-s| := by
  sorry

theorem finite_thresholds (r : ℝ) (hr : 0 ≤ r) (s : Finset ℝ)
    (hs : ∀ a ∈ s, |a| ≤ 2*r) :
    ∃ (u : Finset ℝ) (lo : ℝ → ℝ), s ⊆ u ∧
      (∀ a ∈ u, lo a ≤ a ∧ a ≤ 2*r) ∧ (∑ a ∈ u, (a - lo a)) = 4*r ∧
      ∀ x ∈ s, ∀ t : ℝ, t ≤ r →
        (∑ a ∈ u, if a ≤ x then step (lo a) a t else 0) = halfSq (x+t) := by
  sorry

end
end SingleCopyGisin.Svetlichny

namespace SingleCopyGisin.Svetlichny

open scoped BigOperators
noncomputable section

variable {X Y A B U I L : Type} [Fintype A] [Fintype B] [Fintype U] [Fintype I] [Fintype L]

def law (M : X → Ensemble A) (N : Y → Ensemble B) : Table X Y A B :=
  fun x y a b => (M x).p a * (N y).p b * kernel ((M x).t a) ((N y).t b)

structure Transport (N : Y → Ensemble B) (U : Type) [Fintype U] [DecidableEq B] where
  mass : U → ℝ
  nonneg : ∀ u, 0 ≤ mass u
  total : ∑ u, mass u = 1
  label : Y → U → B
  sends : ∀ y b, ∑ u, (if label y u = b then mass u else 0) = (N y).p b

def density (M : X → Ensemble A) (w : U → ℝ) (v : U → Vec) (x : X) (a : A) (u : U) :=
  (M x).p a * w u * kernel ((M x).t a) (v u)

namespace Transport
variable [DecidableEq B] {N : Y → Ensemble B}

def v (T : Transport N U) (y : Y) (u : U) : Vec := (N y).t (T.label y u)
def lifted (T : Transport N U) (M : X → Ensemble A) : Table X Y A U :=
  fun x y => density M T.mass (T.v y) x

end Transport

structure Layer (X Y A U : Type) [Fintype A] [Fintype U] where
  P : Pad U
  R : Response X A
  F : X → A → ℝ
  g : Y → U → ℝ
  g₀ : U → ℝ
  nonneg : ∀ x a, 0 ≤ F x a
  mean : ∀ x, ∑ a, F x a ≤ 1
  lower : ∀ y u, 0 ≤ g y u
  upper : ∀ y u, g y u ≤ P.D u

def Layer.value (E : Layer X Y A U) := E.P.complete E.R E.F E.g
def Layer.base (E : Layer X Y A U) (x : X) (a : A) (u : U) :=
  E.P.complete E.R E.F (fun _ : Unit => E.g₀) x () a u

def remainder (M : X → Ensemble A) (w : U → ℝ) (z : U → Vec) (E : L → Layer X Y A U)
    (x : X) (a : A) (u : U) := density M w z x a u - ∑ l, (E l).base x a u

theorem local_of_layers [DecidableEq B] {N : Y → Ensemble B}
    (M : X → Ensemble A) (T : Transport N U) (z : U → Vec)
    (E : L → Layer X Y A U) (H : I → Correction X Y A U) (x₀ : X) (y₀ : Y)
    (hd : ∀ x y a u, T.lifted M x y a u - density M T.mass z x a u -
      ∑ l, ((E l).value x y a u - (E l).base x a u) =
        ∑ i, (H i).f x a * (H i).g y u)
    (hb : ∀ x a u, ∑ i, (H i).reserve x a u ≤ remainder M T.mass z E x a u) :
    Local (law M N) := by
  sorry

end
end SingleCopyGisin.Svetlichny

namespace SingleCopyGisin.Svetlichny

open scoped BigOperators
noncomputable section

variable {X Y A B : Type} [Fintype A] [Fintype B] {n : ℕ} {d : Fin n → ℕ}

def HasLayers (M : X → Ensemble A) (N : Y → Ensemble B) : Prop := by
  classical
  exact ∃ (u l i : ℕ) (T : Transport N (Fin u)) (z : Fin u → Vec)
    (E : Fin l → Layer X Y A (Fin u)) (H : Fin i → Correction X Y A (Fin u)),
    (∀ x y a b, T.lifted M x y a b - density M T.mass z x a b -
      ∑ k, ((E k).value x y a b - (E k).base x a b) =
        ∑ k, (H k).f x a * (H k).g y b) ∧
    (∀ x a b, ∑ k, (H k).reserve x a b ≤ remainder M T.mass z E x a b)

def MeasuredLayers (V : Encoder d) : Prop :=
  ∀ (X : Type) [Fintype X] (T : Fin n → Type) [∀ i, Fintype (T i)]
    (A : Type) [Fintype A] (C : Fin n → Type) [∀ i, Fintype (C i)]
    (M : X → Frame (Fin 2) A) (N : (i : Fin n) → T i → Frame (Fin (d i)) (C i)),
    HasLayers (fun x => bloch (M x)) (fun y : Config T =>
      transposeBloch (compress V (productFrame (fun i => N i (y i)))))

theorem genuine_local_of_open_layers (hd : ∀ i, 2 ≤ d i)
    (U : Set (Word d → Fin 2 → ℂ)) (hU : IsOpen U) (V : Encoder d) (hV : V.row ∈ U)
    (h : ∀ W : Encoder d, W.row ∈ U → MeasuredLayers W) :
    ∃ W : Encoder d, Genuine (encoded W) ∧ POVMLocal W ∧ FrameLocal W := by
  sorry

end
end SingleCopyGisin.Svetlichny

namespace SingleCopyGisin.Svetlichny
noncomputable section

structure Cells (U I : Type) [Fintype U] where
  cell : U → I
  e : I → U → ℝ
  total : ∀ i, ∑ u, e i u = 1
  support : ∀ i u, cell u ≠ i → e i u = 0
  nonneg : ∀ i u, 0 ≤ e i u

variable {U : Type} [Fintype U]

structure Partition (w : U → ℝ) (I : Type) (K : ℝ) extends Cells U I where
  nonnegative : ∀ u, 0 ≤ w u
  sum : ∑ u, w u = 1
  norm : ∀ i u, e i u ≤ K * w u
  large : 1 ≤ K

variable {X Y A B U I : Type} [Fintype A] [Fintype B] [Fintype U] [Fintype I]
variable [DecidableEq B] [DecidableEq I] {M : X → Ensemble A} {N : Y → Ensemble B}
variable {T : Transport N U} {y₀ : Y}

structure Matching (T : Transport N U) (y₀ : Y) (I : Type) [Fintype I]
    extends Partition T.mass I sizeBound where
  z : I → Vec
  b : I → Vec
  h : I → U → ℝ
  card : (Fintype.card I : ℝ) ≤ sizeBound
  unit : ∀ i, dot (z i) (z i) = 1
  unit_b : ∀ i, dot (b i) (b i) = 1
  orthogonal : ∀ i, dot (z i) (b i) = 0
  cap_nonneg : ∀ i u, 0 ≤ h i u
  cap_total : ∀ i, ∑ u, h i u = 1
  cap_bound : ∀ i u, h i u ≤ 16384*T.mass u
  cap : ∀ i u, h i u ≠ 0 → distSq (b i) (T.v y₀ u) ≤ (1/32)^2
  near : ∀ y u, distSq (z (cell u)) (T.v y u) ≤ (radius/10)^2
  close : ∀ y u i, |T.v y u i - T.v y₀ u i| ≤ displacement

namespace Matching
variable (C : Matching T y₀ I)

def link (i j : I) := compatible (C.z i) (C.z j)

def Five : Prop := ∀ i j : I, ∃ s : Fin 5 → I,
  (∀ t, C.link i (s t) ∧ C.link (s t) j) ∧
  ∀ t v, t ≠ v → 4*radius^2 ≤ distSq (C.z (s t)) (C.z (s v))

end Matching
end
end SingleCopyGisin.Svetlichny

namespace SingleCopyGisin.Svetlichny
noncomputable section

variable {X Y A B : Type} [Fintype A] [Fintype B] {n : ℕ} {d : Fin n → ℕ}

def Matched (N : Y → Ensemble B) : Prop := by
  classical
  exact ∀ y₀ : Y, ∃ (u m : ℕ) (T : Transport N (Fin u)) (C : Matching T y₀ (Fin m)), C.Five

theorem Matched.locality [Fintype X] {N : Y → Ensemble B}
    (h : Matched N) (M : X → Ensemble A) : Local (law M N) := by
  sorry

def ProductMatching (V : Encoder d) : Prop :=
  ∀ (T : Fin n → Type) [∀ i, Fintype (T i)]
    (C : Fin n → Type) [∀ i, Fintype (C i)] (N : (i : Fin n) → T i → Frame (Fin (d i)) (C i)),
    Matched (fun y : Config T =>
      transposeBloch (compress V (productFrame (fun i => N i (y i)))))

theorem ProductMatching.frame {V : Encoder d} (h : ProductMatching V) : FrameLocal V := by
  sorry

theorem genuine_local_of_open_matching (hd : ∀ i, 2 ≤ d i)
    (U : Set (Word d → Fin 2 → ℂ)) (hU : IsOpen U) (V : Encoder d) (hV : V.row ∈ U)
    (h : ∀ W : Encoder d, W.row ∈ U → ProductMatching W) :
    ∃ W : Encoder d, Genuine (encoded W) ∧ POVMLocal W ∧ FrameLocal W := by
  sorry

abbrev triple (d : ℕ) := fun _ : Fin 3 => d

theorem four_of_open_matching {d : ℕ} (hd : 2 ≤ d)
    (U : Set (Word (triple d) → Fin 2 → ℂ)) (hU : IsOpen U)
    (V : Encoder (triple d)) (hV : V.row ∈ U)
    (h : ∀ W : Encoder (triple d), W.row ∈ U → ProductMatching W) :
    ∃ W : Encoder (triple d), Genuine (encoded W) ∧ POVMLocal W ∧ FrameLocal W := by
  sorry

end
end SingleCopyGisin.Svetlichny

namespace SingleCopyGisin.Svetlichny
noncomputable section

variable {R Y B : Type} [Fintype R] [Fintype Y] [Fintype B]
variable {m n : ℕ} {d : Fin n → ℕ} {w : R → ℝ} {S : R → Vec → Prop} {L : ℝ}

structure Coupling (w : R → ℝ) (N : Ensemble B) (S : R → Vec → Prop) where
  K : Response R B
  sends : ∀ b, ∑ r, w r * K.prob r b = N.p b
  support : ∀ r b, K.prob r b ≠ 0 → S r (N.t b)

structure Tiling (w : R → ℝ) (S : R → Vec → Prop) (m : ℕ)
    extends Partition w (Fin m) sizeBound where
  z : Fin m → Vec
  b : Fin m → Vec
  h : Fin m → R → ℝ
  card : (Fintype.card (Fin m) : ℝ) ≤ sizeBound
  unit : ∀ i, dot (z i) (z i) = 1
  unit_b : ∀ i, dot (b i) (b i) = 1
  orthogonal : ∀ i, dot (z i) (b i) = 0
  cap_nonneg : ∀ i r, 0 ≤ h i r
  cap_total : ∀ i, ∑ r, h i r = 1
  cap_bound : ∀ i r, h i r ≤ 16384*w r
  cap : ∀ i r v, S r v → h i r ≠ 0 → distSq (b i) v ≤ (1/32)^2
  near : ∀ r v, S r v → distSq (z (cell r)) v ≤ (radius/10)^2
  close : ∀ r v u, S r v → S r u → ∀ i, |v i - u i| ≤ displacement
  five : ∀ i j, ∃ s : Fin 5 → Fin m,
    (∀ t, compatible (z i) (z (s t)) ∧ compatible (z (s t)) (z j)) ∧
    ∀ t v, t ≠ v → 4*radius^2 ≤ distSq (z (s t)) (z (s v))

def Covers (V : Encoder d) (w : R → ℝ) (S : R → Vec → Prop) : Prop :=
  ∀ (B : Fin n → Type) [∀ i, Fintype (B i)] (M : ∀ i, Frame (Fin (d i)) (B i)),
    Nonempty (Coupling w (transposeBloch (compress V (productFrame M))) S)

theorem Covers.matching {V : Encoder d} (h : Covers V w S) (C : Tiling w S m) :
    ProductMatching V := by
  sorry

def gap (u v : Fin 2 → ℂ) := ∑ j, ‖u j - v j‖^2

end
noncomputable section

variable {R B : Type} [Fintype R] [Fintype B]
variable {w : R → ℝ} {S : R → Vec → Prop} {m n : ℕ} {d : Fin n → ℕ}

structure Tests (S : R → Vec → Prop) where
  edge : R → R → Prop
  refl : ∀ i, edge i i
  symm : ∀ i j, edge i j → edge j i
  root : R
  connected : ∀ i, Relation.ReflTransGen edge root i
  f : R → Vec → ℝ
  nonneg : ∀ i v, dot v v = 1 → 0 ≤ f i v
  total : ∀ v, dot v v = 1 → ∑ i, f i v = 1
  support : ∀ i j v, dot v v = 1 → edge i j → f j v ≠ 0 → S i v

namespace Tests
variable (F : Tests S) (N : Ensemble B)

def average (j : R) := ∑ b, N.p b * F.f j (N.t b)

def Accurate (w : R → ℝ) (V : Encoder d) (ε : ℝ) : Prop :=
  ∀ (B : Fin n → Type) [∀ i, Fintype (B i)] (M : ∀ i, Frame (Fin (d i)) (B i)) (i : R),
    |F.average (transposeBloch (compress V (productFrame M))) i - w i| < ε

theorem sufficient (C : Tiling w S m) (hw : ∀ i, 0 < w i) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {n : ℕ} {d : Fin n → ℕ} (V : Encoder d),
      F.Accurate w V ε → ProductMatching V := by
  sorry

def Regular (F : Tests S) (L : ℝ) : Prop := 1 ≤ L ∧
  ∀ i t v, dot t t = 1 → dot v v = 1 → (F.f i t - F.f i v)^2 ≤ L*distSq t v

end Tests
end
noncomputable section

variable {R B : Type} [Fintype R] [Fintype B] {S : R → Vec → Prop}
variable {n m : ℕ} {d : Fin n → ℕ} {w : R → ℝ} {L : ℝ}

namespace Tests

variable (F : Tests S)

theorem uniform (hr : F.Regular L) (V W : Encoder d) (M : Frame (Word d) B) (i : R) :
    (F.average (transposeBloch (compress V M)) i -
      F.average (transposeBloch (compress W M)) i)^2 ≤
        4*L*∑ z, gap (V.row z) (W.row z) := by
  sorry

theorem genuine (C : Tiling w S m) (hw : ∀ i, 0 < w i) (hr : F.Regular L) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {n : ℕ} {d : Fin n → ℕ}, (∀ i, 2 ≤ d i) →
      ∀ V : Encoder d, F.Accurate w V ε →
        ∃ W : Encoder d, Genuine (encoded W) ∧ POVMLocal W ∧ FrameLocal W := by
  sorry

theorem four (C : Tiling w S m) (hw : ∀ i, 0 < w i) (hr : F.Regular L)
    (h : ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, 2 ≤ k ∧ ∃ V : Encoder (triple k), F.Accurate w V ε) :
    ∃ (k : ℕ) (_ : 2 ≤ k) (W : Encoder (triple k)),
      Genuine (encoded W) ∧ POVMLocal W ∧ FrameLocal W := by
  sorry

end Tests
end
end SingleCopyGisin.Svetlichny

namespace SingleCopyGisin.Svetlichny
noncomputable section

abbrev qubits (k : ℕ) := fun _ : Fin k => 2

namespace Tests
variable {R : Type} [Fintype R] {S : R → Vec → Prop} {w : R → ℝ}
variable {m k : ℕ} {L ε : ℝ} {F : Tests S}

theorem all_qubits (F : Tests S) (C : Tiling w S m) (hw : ∀ i, 0 < w i) (hr : F.Regular L)
    (h : ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, 1 ≤ k ∧ ∃ V : Encoder (triple (2^k)), F.Accurate w V ε) :
    ∃ (k : ℕ) (_ : 1 ≤ k) (W : Encoder (qubits (3*k))),
      Genuine (encoded W) ∧ POVMLocal W ∧ FrameLocal W := by
  sorry

end Tests
end
end SingleCopyGisin.Svetlichny

namespace SingleCopyGisin.Svetlichny
open scoped BigOperators
noncomputable section

variable {A Z : Type} [Fintype A] [Fintype Z] {d : ℕ}

def energy (u : Z → ℂ) := ∑ z, ‖u z‖^2

theorem energy_nonneg (u : Z → ℂ) : 0 ≤ energy u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem energy_scale (r : ℝ) (u : Z → ℂ) :
    energy (fun z => (r : ℂ) * u z) = r^2 * energy u := by
  simp [energy,mul_pow,Complex.norm_real,Real.norm_eq_abs,Finset.mul_sum]

abbrev Ray (d : ℕ) := {u : Fin d → ℂ // energy u = 1}

variable [NeZero d]

def ray (u : Fin d → ℂ) : Ray d :=
  if h : energy u = 0 then
    ⟨fun i => if i = 0 then 1 else 0,by simp [energy,apply_ite (fun z : ℂ => ‖z‖^2)]⟩
  else
    ⟨fun i => ((Real.sqrt (energy u))⁻¹ : ℝ) * u i,by
      rw [energy_scale,inv_pow,Real.sq_sqrt (energy_nonneg _),inv_mul_cancel₀ h]⟩

structure Distribution (A : Type) [Fintype A] where
  p : A → ℝ
  nonneg : ∀ a, 0 ≤ p a
  total : ∑ a, p a = 1

namespace Frame

def sampling (M : Frame (Fin d) A) : Distribution A where
  p a := energy (M.row a) / d
  nonneg a := div_nonneg (energy_nonneg _) (by positivity)
  total := by
    unfold energy
    rw [← Finset.sum_div,Finset.sum_comm]
    simp [M.norm_col,NeZero.ne d]

theorem isotropic (M : Frame (Fin d) A) (i j : Fin d) :
    ∑ a, (M.sampling.p a : ℂ) * (star ((ray (M.row a)).val i) * (ray (M.row a)).val j) =
      (if i = j then 1 else 0) / (d : ℂ) := by
  sorry

end Frame

def spin (u : Fin 2 → ℂ) : Vec :=
  transposeDir (if energy u / ((2:ℕ) : ℝ) = 0 then ![0,0,1] else fun i => raw u i / (energy u / ((2:ℕ) : ℝ)))

def moment (f : Vec → ℝ) (u : Fin 2 → ℂ) := energy u / ((2:ℕ) : ℝ) * f (spin u)

end
end SingleCopyGisin.Svetlichny

namespace SingleCopyGisin.Svetlichny
open scoped BigOperators
noncomputable section

variable {A I R : Type} [Fintype A] [Fintype I] [Fintype R]
variable {B : I → Type} [∀ i, Fintype (B i)] {S : R → Vec → Prop}

namespace Distribution

def mean (P : Distribution A) (g : A → ℝ) := ∑ a, P.p a * g a

def independent [DecidableEq I] (P : ∀ i, Distribution (B i)) : Distribution (Config B) where
  p a := ∏ i, (P i).p (a i)
  nonneg a := Finset.prod_nonneg fun i _ => (P i).nonneg _
  total := by
    rw [← Fintype.prod_sum (fun i => (P i).p)]
    simp [fun i => (P i).total]

end Distribution

variable {d : ℕ}

def productRay (u : Fin 3 → Ray d) (z : Word (triple d)) := ∏ i, (u i).val (z i)

def projectRay (V : Encoder (triple d)) (u : Fin 3 → Ray d) (j : Fin 2) :=
  ∑ z, productRay u z * V.row z j

def score (V : Encoder (triple d)) (f : Vec → ℝ) (u : Fin 3 → Ray d) :=
  (d : ℝ)^3 * moment f (projectRay V u)

variable [NeZero d] {C : Fin 3 → Type} [∀ i, Fintype (C i)]
variable (M : ∀ i, Frame (Fin d) (C i))

def outcomeRays (b : Config C) (i : Fin 3) := ray ((M i).row (b i))

theorem Tests.average_eq (F : Tests S) (V : Encoder (triple d)) (i : R) :
    F.average (transposeBloch (compress V (productFrame M))) i =
    (Distribution.independent fun j => (M j).sampling).mean
      (fun b => score V (F.f i) (outcomeRays M b)) := by
  sorry

end
end SingleCopyGisin.Svetlichny

namespace SingleCopyGisin.Svetlichny
open scoped BigOperators
noncomputable section

namespace Distribution

variable {I A J : Type} [Fintype I] [DecidableEq I] [Fintype A] [Fintype J]
variable {B : I → Type} [∀ i, Fintype (B i)] {n : ℕ}

def uniform (J : Type) [Fintype J] [Nonempty J] : Distribution J where
  p _ := 1 / Fintype.card J
  nonneg _ := by positivity
  total := by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one_div]
    exact div_self (by positivity)

def sample (P : Distribution A) (n : ℕ) : Distribution (Fin n → A) where
  p a := ∏ j, P.p (a j)
  nonneg a := Finset.prod_nonneg fun _ _ => P.nonneg _
  total := by
    rw [← Fintype.prod_sum (fun _ : Fin n => P.p)]
    simp [P.total]

variable (P : ∀ i, Distribution (B i))

def samples (n : ℕ) := independent (B := fun i => Fin n → B i) fun i => (P i).sample n

def select (s : ∀ i, Fin n → B i) (x : I → Fin n) : Config B := fun i => s i (x i)

end Distribution
end
end SingleCopyGisin.Svetlichny

namespace SingleCopyGisin.Svetlichny
open scoped BigOperators
noncomputable section

namespace Distribution
variable {I A : Type} [Fintype I] [Fintype A]

def prob (P : Distribution A) (E : A → Prop) : ℝ := by
  classical
  exact P.mean fun a => if E a then 1 else 0

end Distribution

open Distribution

variable {d n : ℕ} [NeZero d] [NeZero n] {R : Type} [Fintype R] {S : R → Vec → Prop}
variable {B : Fin 3 → Type} [∀ i, Fintype (B i)]

abbrev TripleSample (d n : ℕ) := Fin 3 → Fin n → Ray d

def empiricalScore (V : Encoder (triple d)) (f : Vec → ℝ) (s : TripleSample d n) :=
  (uniform (Fin 3 → Fin n)).mean (fun x => score V f (select s x))

def sampledRays (M : ∀ i, Frame (Fin d) (B i)) (s : ∀ i, Fin n → B i) : TripleSample d n :=
  fun i j => ray ((M i).row (s i j))

theorem Tests.empirical_eq (F : Tests S) (V : Encoder (triple d)) (i : R)
    (M : ∀ j, Frame (Fin d) (B j)) :
    (samples (fun j => (M j).sampling) n).mean (fun s =>
      empiricalScore V (F.f i) (sampledRays M s)) =
        F.average (transposeBloch (compress V (productFrame M))) i := by
  sorry

end
end SingleCopyGisin.Svetlichny

namespace SingleCopyGisin.Svetlichny
open scoped BigOperators
open Distribution
noncomputable section

variable {d n k : ℕ} [NeZero n] {R : Type} [Fintype R] {S : R → Vec → Prop}
variable {w : R → ℝ} {L δ η α : ℝ}

def BoundedSample (s : TripleSample d n) : Prop :=
  ∀ (i : Fin 3) (u : Fin d → ℂ),
    ∑ j, ‖∑ a, (s i j).val a * u a‖^2 ≤ (((2:ℕ) : ℝ)*(n : ℝ)/d) * energy u

def meshError (d k : ℕ) (L : ℝ) :=
  (d : ℝ)^6 * (8*L*((d : ℝ)^3 * (6/(k : ℝ))^2))

namespace Tests
variable (F : Tests S)

end Tests
end
end SingleCopyGisin.Svetlichny

namespace SingleCopyGisin.Svetlichny
open scoped BigOperators
open Distribution
noncomputable section

namespace Distribution

end Distribution

variable {d n k : ℕ} [NeZero d] [NeZero n] {R : Type} [Fintype R] {S : R → Vec → Prop}
variable {w : R → ℝ} {L ε α β δ η : ℝ}

def CovarianceTail (d n : ℕ) [NeZero d] (β : ℝ) : Prop :=
  ∀ (A : Type) [Fintype A] (M : Frame (Fin d) A),
    (M.sampling.sample n).prob (fun s =>
      ¬ ∀ u : Fin d → ℂ, (∑ j, ‖∑ a, (ray (M.row (s j))).val a * u a‖^2) ≤
        (((2:ℕ) : ℝ)*(n : ℝ)/d) * energy u) ≤ β

namespace Tests
variable (F : Tests S)

theorem concentration (hr : F.Regular L) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (ht : CovarianceTail d n β) (hk : 0 < k) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hle : meshError d k L ≤ η^2) {A : Type} [Fintype A] (P : Distribution A)
    (V : A → Encoder (triple d)) (ha : 0 ≤ α)
    (hV : ∀ (s : TripleSample d n), BoundedSample s → ∀ i : R,
      P.prob (fun a => δ < |empiricalScore (V a) (F.f i) s - w i|) ≤ α)
    (hc : (Fintype.card R : ℝ)*(2*k+1:ℝ)^(6*d*n)*α < 1)
    (hε : δ + η + 3*β*(d : ℝ)^3 < ε) :
    ∃ W : Encoder (triple d), F.Accurate w W ε := by
  sorry

end Tests
end
end SingleCopyGisin.Svetlichny

namespace SingleCopyGisin.Svetlichny
open scoped BigOperators Topology
open Filter
noncomputable section

def CovarianceDecay : Prop :=
  ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ᶠ a : ℕ in atTop, ∀ [NeZero a],
    CovarianceTail (a^2) (a^3) ((↑(a^2 : ℕ) : ℝ)*r^a)

variable {R : Type} [Fintype R] {S : R → Vec → Prop}
variable {w : R → ℝ} {m : ℕ} {L : ℝ}

namespace Tests

def EncodingDecay (F : Tests S) (w : R → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ᶠ a : ℕ in atTop, ∀ [NeZero a],
    ∃ (A : Type) (_ : Fintype A) (P : Distribution A) (V : A → Encoder (triple (a^2))),
      ∀ s : TripleSample (a^2) (a^3), BoundedSample s → ∀ i : R,
        P.prob (fun b => δ < |empiricalScore (V b) (F.f i) s - w i|) ≤
          ((2:ℕ) : ℝ)*Real.exp (-(c*(↑(a^2 : ℕ) : ℝ)^3))

variable (F : Tests S)

theorem large_dimension (hr : F.Regular L) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (ht : CovarianceDecay) (hv : F.EncodingDecay w) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ a : ℕ in atTop, ∃ V : Encoder (triple (a^2)), F.Accurate w V ε := by
  sorry

theorem four_and_qubits (C : Tiling w S m) (hw : ∀ i, 0 < w i) (hr : F.Regular L)
    (ht : CovarianceDecay) (hv : F.EncodingDecay w) :
    ∀ᶠ j : ℕ in atTop, ∃ (V : Encoder (triple (2^(j*2)))) (W : Encoder (qubits (3*(j*2)))),
      (Genuine (encoded V) ∧ POVMLocal V ∧ FrameLocal V) ∧
        (Genuine (encoded W) ∧ POVMLocal W ∧ FrameLocal W) := by
  sorry

end Tests
end
end SingleCopyGisin.Svetlichny

namespace SingleCopyGisin.Svetlichny
open Filter
noncomputable section

theorem covariance_decay : CovarianceDecay := by
  sorry

theorem Tests.encodings {R : Type} [Fintype R] {S : R → Vec → Prop}
    {m : ℕ} {w : R → ℝ} {L : ℝ} (F : Tests S) (C : Tiling w S m)
    (hw : ∀ i, 0 < w i) (hr : F.Regular L) (hv : F.EncodingDecay w) :
    ∀ᶠ j : ℕ in atTop, ∃ (V : Encoder (triple (2^(j*2)))) (W : Encoder (qubits (3*(j*2)))),
      (Genuine (encoded V) ∧ POVMLocal V ∧ FrameLocal V) ∧
        (Genuine (encoded W) ∧ POVMLocal W ∧ FrameLocal W) := by
  sorry

end
end SingleCopyGisin.Svetlichny
