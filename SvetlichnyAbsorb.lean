module

public import SvetlichnyCompletion

@[expose] public section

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

theorem sub_eq (H : Correction X Y A B) (x : X) (a : A) :
    H.pos x a - H.neg x a = H.f x a := by
  unfold pos neg
  grind

theorem same_mass (H : Correction X Y A B) (x : X) :
    ∑ a, H.pos x a = ∑ a, H.neg x a := by
  rw [← sub_eq_zero,← Finset.sum_sub_distrib]
  simp_rw [H.sub_eq,H.mean]

def reserve (H : Correction X Y A B) (x : X) (a : A) (b : B) :=
  (fill H.R H.pos x a + fill H.R H.neg x a) * H.D b

theorem reserve_sum (H : Correction X Y A B) (x : X) (b : B) :
    ∑ a, H.reserve x a b = 2 * H.D b := by
  simp only [reserve, ← Finset.sum_mul,Finset.sum_add_distrib,fill_total]
  ring

theorem reserve_bound (H : Correction X Y A B) (x : X) (a : A) (b : B) :
    H.reserve x a b ≤ (|H.f x a| + 2 * H.R.prob x a) * H.D b := by
  apply mul_le_mul_of_nonneg_right _ (H.nonneg b)
  have hp : 0 ≤ (∑ i, H.pos x i) * H.R.prob x a :=
    mul_nonneg (Finset.sum_nonneg fun _ _ => le_max_right _ _) (H.R.nonneg _ _)
  have he : H.pos x a + H.neg x a = |H.f x a| := by unfold pos neg; grind
  unfold fill
  rw [← H.same_mass]
  linarith

theorem absorb (H : Correction X Y A B) :
    InCone (fun x y a b => H.reserve x a b + H.f x a * H.g y b) := by
  let w := ∑ b, H.D b
  have hw : 0 ≤ w := Finset.sum_nonneg fun b _ => H.nonneg b
  have hp (x : X) (a : A) : 0 ≤ fill H.R H.pos x a :=
    fill_nonneg _ (fun _ _ => le_max_right _ _) H.norm x a
  have hn (x : X) (a : A) : 0 ≤ fill H.R H.neg x a :=
    fill_nonneg _ (f := H.neg) (fun _ _ => le_max_right _ _)
      (fun u => by rw [← H.same_mass]; exact H.norm u) x a
  have hp' (y : Y) (b : B) : 0 ≤ H.D b + H.g y b := by
    linarith [(abs_le.mp (H.bound y b)).1]
  have hn' (y : Y) (b : B) : 0 ≤ H.D b - H.g y b :=
    sub_nonneg.mpr (abs_le.mp (H.bound y b)).2
  have P := cone_product _ _ hp (fill_total H.R H.pos) hp' hw
    (fun y => by rw [Finset.sum_add_distrib,H.integral,add_zero])
  have N := cone_product _ _ hn (fill_total H.R H.neg) hn' hw
    (fun y => by rw [Finset.sum_sub_distrib,H.integral,sub_zero])
  convert P.add N using 1
  funext x y a b
  simp only [Pi.add_apply,reserve,fill,← H.same_mass]
  linear_combination -H.g y b * H.sub_eq x a

end Correction

theorem absorb_sum (H : I → Correction X Y A B)
    (J : X → A → B → ℝ) (x₀ : X) (hJ : ∀ x b, ∑ a, J x a b = ∑ a, J x₀ a b)
    (hb : ∀ x a b, ∑ i, (H i).reserve x a b ≤ J x a b) :
    InCone (fun x y a b => J x a b + ∑ i, (H i).f x a * (H i).g y b) := by
  let p (x : X) (a : A) (b : B) := J x a b - ∑ i, (H i).reserve x a b
  let w (b : B) := ∑ a, p x₀ a b
  have hp (x : X) (a : A) (b : B) : 0 ≤ p x a b := sub_nonneg.mpr (hb x a b)
  have ht (x : X) (b : B) : ∑ a, p x a b = w b := by
    simp only [p,w,Finset.sum_sub_distrib]
    rw [hJ x,Finset.sum_comm,Finset.sum_comm (s := Finset.univ (α := A))]
    simp only [Correction.reserve_sum]
  have h := cone_shared (Y := Y) p w (fun b => Finset.sum_nonneg fun a _ => hp x₀ a b) hp ht
  have g := cone_sum Finset.univ _ (fun i _ => (H i).absorb)
  convert h.add g using 1
  funext x y a b
  simp only [Pi.add_apply,Finset.sum_apply,p,Finset.sum_add_distrib]
  ring

end
end SingleCopyGisin.Svetlichny
