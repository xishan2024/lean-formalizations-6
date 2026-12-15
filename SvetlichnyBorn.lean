module

public import RankBornTotal
public import Mathlib.Analysis.Matrix.Order
public import SvetlichnyLocal

@[expose] public section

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

theorem pairProb_swap (M : Frame (Fin 2) A) (N : Frame (Fin 2) B) (a : A) (b : B) :
    pairProb M N a b = pairProb N M b a := by simp [pairProb,mul_comm]

theorem pairProb_left (M : Frame (Fin 2) A) (N : Frame (Fin 2) B) (a : A) :
    ∑ b, pairProb M N a b = mass M a := by
  simp_rw [pairProb_swap M N]
  unfold pairProb mass
  rw [← Finset.sum_div]
  exact congrArg (fun t : ℝ => t / 2) (rankLeafAmplitude_parseval N.row (M.row a) N.complete)

theorem pairProb_right (M : Frame (Fin 2) A) (N : Frame (Fin 2) B) (b : B) :
    ∑ a, pairProb M N a b = mass N b := by
  simp_rw [pairProb_swap M N]
  exact pairProb_left N M b

theorem schmidt_half (U : Basis 2) (N : Frame (Fin 2) B) (a : Fin 2) :
    ∑ b, pairProb (projective U) N a b = 1/2 := by
  rw [pairProb_left, mass]
  have H : ∑ j, ‖U.coef j a‖ ^ 2 = 1 :=
    (Frame.mk U.coef U.inner).norm_col a
  simp only [projective,norm_star,H]

theorem born_encoded (V : Encoder d) (U : (i : Fin (n+1)) → Basis (dims d i))
    (a : Fin 2) (b : Word d) :
    born (encoded V) U (splitWord d (a,b)) =
      pairProb (projective (U 0))
        (compress V (productFrame (d := d) (fun i => projective (U i.succ)))) a b := by
  unfold born pairProb
  rw [← (splitWord d).sum_comp, Fintype.sum_prod_type]
  have h (z : Word d) (j : Fin 2) :
      (encoded V).amp (splitWord d (j,z)) = V.row z j / (Real.sqrt 2 : ℂ) := by
    simp only [encoded,Equiv.symm_apply_apply]
  simp only [h, Fin.prod_univ_succ, projective, compress, productFrame, Finset.mul_sum,
    ← mul_div_assoc, ← Finset.sum_div, norm_div, div_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  congr 3
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro z _
  rw [mul_assoc]
  rfl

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

def radius : ℝ := 1/10^6
def displacement : ℝ := 2/2^400
def sizeBound : ℝ := 10^18

def compatible (z w : Vec) := -(1/2 : ℝ) ≤ dot z w

end
end SingleCopyGisin.Svetlichny
