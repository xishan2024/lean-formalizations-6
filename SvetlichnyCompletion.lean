module

public import SvetlichnyMixture

@[expose] public section

namespace SingleCopyGisin.Svetlichny

open scoped BigOperators
noncomputable section

variable {X Y A B : Type} [Fintype A] [Fintype B]

def fill (R : Response X A) (f : X → A → ℝ) (x : X) (a : A) : ℝ :=
  f x a + (1 - ∑ i, f x i) * R.prob x a

theorem fill_total (R : Response X A) (f : X → A → ℝ) (x : X) :
    ∑ a, fill R f x a = 1 := by
  simp only [fill,Finset.sum_add_distrib,← Finset.mul_sum,R.total]
  ring

theorem fill_nonneg (R : Response X A) {f : X → A → ℝ}
    (hf : ∀ x a, 0 ≤ f x a) (hm : ∀ x, ∑ a, f x a ≤ 1) (x : X) (a : A) :
    0 ≤ fill R f x a :=
  add_nonneg (hf x a) (mul_nonneg (sub_nonneg.mpr (hm x)) (R.nonneg x a))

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

theorem extend_total (P : Pad B) (g : Y → B → ℝ) (y : Y) :
    ∑ b, P.extend g y b = P.c := by
  simp only [extend,Finset.sum_add_distrib,← Finset.mul_sum,P.h_total]
  ring

theorem complement_total (P : Pad B) (g : Y → B → ℝ) (y : Y) :
    ∑ b, (P.W b - P.extend g y b) = P.c := by
  rw [Finset.sum_sub_distrib,P.extend_total]
  simp only [W,Finset.sum_add_distrib,← Finset.mul_sum,P.h_total,c]
  ring

def complete (P : Pad B) (R : Response X A) (f : X → A → ℝ) (g : Y → B → ℝ) :
    Table X Y A B := fun x y a b =>
  fill R f x a * P.extend g y b + R.prob x a * (P.W b - P.extend g y b)

theorem complete_cone (P : Pad B) (R : Response X A)
    {f : X → A → ℝ} {g : Y → B → ℝ}
    (hf : ∀ x a, 0 ≤ f x a) (hm : ∀ x, ∑ a, f x a ≤ 1)
    (hg : ∀ y b, 0 ≤ g y b) (hd : ∀ y b, g y b ≤ P.D b) :
    InCone (P.complete R f g) := by
  have hc : 0 ≤ P.c := Finset.sum_nonneg fun b _ => P.nonneg b
  have e (y : Y) (b : B) : 0 ≤ P.extend g y b :=
    add_nonneg (hg y b) (mul_nonneg (sub_nonneg.mpr (Finset.sum_le_sum
      fun i _ => hd y i)) (P.h_nonneg b))
  have s (y : Y) (b : B) : 0 ≤ P.W b - P.extend g y b := by
    unfold W extend
    have h := mul_nonneg (Finset.sum_nonneg (s := Finset.univ) fun i _ => hg y i) (P.h_nonneg b)
    linarith [hd y b]
  exact (cone_product _ _ (fill_nonneg R hf hm) (fill_total R f) e hc
    (P.extend_total g)).add (cone_product _ _ R.nonneg R.total s hc (P.complement_total g))

theorem complete_right (P : Pad B) (R : Response X A) (f : X → A → ℝ) (g : Y → B → ℝ)
    (x : X) (y : Y) (b : B) : ∑ a, P.complete R f g x y a b = P.W b := by
  simp only [complete, Finset.sum_add_distrib, ← Finset.sum_mul, fill_total, R.total]
  ring

theorem complete_left (P : Pad B) (R : Response X A) (f : X → A → ℝ) (g : Y → B → ℝ)
    (x : X) (y : Y) (a : A) :
    ∑ b, P.complete R f g x y a b = (fill R f x a + R.prob x a) * P.c := by
  simp only [complete,Finset.sum_add_distrib,← Finset.mul_sum,P.extend_total,P.complement_total]
  ring

theorem complete_eq (P : Pad B) (R : Response X A) (f : X → A → ℝ) (g : Y → B → ℝ)
    (x : X) (y : Y) (a : A) (b : B) (hr : R.prob x a = 0) (hh : f x a * P.h b = 0) :
    P.complete R f g x y a b = f x a * g y b := by
  simp only [complete,fill,extend,hr]
  linear_combination (P.c - ∑ u, g y u) * hh

theorem complete_sub (P : Pad B) (R : Response X A) (f : X → A → ℝ) (g g' : Y → B → ℝ)
    (x : X) (y : Y) (a : A) (b : B) :
    P.complete R f g x y a b - P.complete R f g' x y a b =
      (f x a - (∑ i, f x i) * R.prob x a) *
        (g y b - g' y b - (∑ u, (g y u - g' y u)) * P.h b) := by
  simp only [complete,fill,extend,Finset.sum_sub_distrib]
  ring

end Pad

end
end SingleCopyGisin.Svetlichny
