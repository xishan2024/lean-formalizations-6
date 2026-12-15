module

public import SvetlichnyBloch
public import Mathlib.Analysis.Matrix.Order

@[expose] public section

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

theorem refine_effect (M : POVM Z A) [DecidableEq A] (a : A) (z w : Z) :
    (∑ b : A × Z, if b.1 = a then star (M.refine.row b z) * M.refine.row b w else 0) =
      M.effect a z w := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, refine, M.root_gram]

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
  simp_rw [fun i => ((M i).refine_effect (b i) (z i) (w i)).symm]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro u _
  by_cases h : forget d u = b
  · subst b
    simp [forget,jointFrame,productFrame,star_prod,Finset.prod_mul_distrib]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    rw [ite_eq_right h]
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm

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
  intro X _ T _ A _ _ C _ _ M N
  exact (h X T (A × Fin 2) (fun i => C i × Fin (d i)) (fun x => (M x).refine)
    (fun i y => (N i y).refine)).coarsen (fun _ => Prod.fst) (fun _ => forget d)

theorem FrameLocal.basis {V : Encoder d} (h : FrameLocal V)
    [Fintype X] [∀ i, Fintype (T i)]
    (M : X → Basis 2) (N : (i : Fin n) → T i → Basis (d i)) :
    Local (fun x (y : Config T) a b =>
      born (encoded V) (Fin.cons (α := fun i => Basis (dims d i)) (M x)
        (fun i => N i (y i))) (splitWord d (a,b))) := by
  simp_rw [born_encoded]
  exact h X T (Fin 2) (fun i => Fin (d i)) (fun x => projective (M x))
    (fun i y => projective (N i y))

end
end SingleCopyGisin.Svetlichny
