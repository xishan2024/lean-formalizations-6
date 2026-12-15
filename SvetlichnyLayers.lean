module

public import SvetlichnyTransport
public import SvetlichnyCaps

@[expose] public section

namespace SingleCopyGisin.Svetlichny
open scoped BigOperators
noncomputable section

variable {X Y A U : Type} [Fintype A] [Fintype U]

theorem Pad.complete_bound (P : Pad U) (R : Response X A) (f : X → A → ℝ)
    (g : Y → U → ℝ) (hg : ∀ y u, 0 ≤ g y u) (hd : ∀ y u, g y u ≤ P.D u)
    (x : X) (y : Y) (a : A) (u : U) {p : ℝ} (hp : 0 ≤ p) (hf : f x a ≤ p)
    (hm : 0 ≤ ∑ a, f x a) (hr : R.prob x a ≤ 9*p) :
    P.complete R f g x y a u ≤ 10*p * P.W u := by
  have hn : 0 ≤ P.extend g y u :=
    add_nonneg (hg y u) (mul_nonneg (sub_nonneg.mpr (Finset.sum_le_sum
      fun i _ => hd y i)) (P.h_nonneg u))
  have hu : P.extend g y u ≤ P.W u := by
    unfold W extend
    have h := mul_nonneg (Finset.sum_nonneg (s := Finset.univ) fun i _ => hg y i) (P.h_nonneg u)
    linarith [hd y u]
  have hF : fill R f x a ≤ 10*p := by
    unfold fill
    linarith [mul_nonneg hm (R.nonneg x a)]
  unfold complete
  linarith [mul_le_mul_of_nonneg_right hF hn,
    mul_le_mul_of_nonneg_right (show R.prob x a ≤ 10*p by linarith) (sub_nonneg.mpr hu)]

theorem Layer.value_sub_base (E : Layer X Y A U) (x : X) (y : Y) (a : A) (u : U) :
    E.value x y a u - E.base x a u =
      (E.F x a - (∑ i, E.F x i) * E.R.prob x a) *
        (E.g y u - E.g₀ u - (∑ v, (E.g y v - E.g₀ v)) * E.P.h u) :=
  E.P.complete_sub E.R E.F E.g (fun _ => E.g₀) x y a u

structure Sector (M : X → Ensemble A) (Y U : Type) [Fintype U] (r : ℝ) where
  R : Response X A
  w : U → ℝ
  h : U → ℝ
  active : X → A → Prop
  s : X → A → ℝ
  t : Y → U → ℝ
  t₀ : U → ℝ
  radius : 0 ≤ r
  weight : ∀ u, 0 ≤ w u
  positive : ∀ u, 0 ≤ h u
  total : ∑ u, h u = 1
  s_bound : ∀ x a, active x a → |s x a| ≤ 2*r
  t_bound : ∀ y u, w u ≠ 0 → t y u ≤ r
  t₀_bound : ∀ u, w u ≠ 0 → t₀ u ≤ r
  shared_bound : ∀ x a, R.prob x a ≤ 9*(M x).p a

namespace Sector
variable {M : X → Ensemble A} {r : ℝ}

def pad (S : Sector M Y U r) (a b : ℝ) (hab : a ≤ b) : Pad U where
  D u := 3*r*(b-a)*S.w u
  h := S.h
  nonneg u := mul_nonneg (mul_nonneg (by linarith [S.radius]) (sub_nonneg.mpr hab)) (S.weight u)
  h_nonneg := S.positive
  h_total := S.total

def left (S : Sector M Y U r) (b : ℝ) (x : X) (a : A) : ℝ := by
  classical
  exact if S.active x a ∧ b ≤ S.s x a then (M x).p a else 0

theorem left_le (S : Sector M Y U r) (b : ℝ) (x : X) (a : A) :
    S.left b x a ≤ (M x).p a := by
  unfold left
  split <;> [exact le_rfl; exact (M x).nonneg a]

theorem left_nonneg (S : Sector M Y U r) (b : ℝ) (x : X) (a : A) :
    0 ≤ S.left b x a := by
  unfold left
  split <;> [exact (M x).nonneg a; exact le_rfl]

def layer (S : Sector M Y U r) (a b : ℝ) (hab : a ≤ b) (hb : b ≤ 2*r) : Layer X Y A U where
  P := S.pad a b hab
  R := S.R
  F := S.left b
  g y u := step a b (S.t y u) * S.w u
  g₀ u := step a b (S.t₀ u) * S.w u
  nonneg := S.left_nonneg b
  mean x := (Finset.sum_le_sum (fun i _ => S.left_le b x i)).trans_eq (M x).total
  lower y u := mul_nonneg (step_nonneg hab _) (S.weight u)
  upper y u := by
    by_cases hu : S.w u = 0
    · simp [pad,hu]
    · exact mul_le_mul_of_nonneg_right (step_bound hab hb (S.t_bound y u hu) S.radius) (S.weight u)

theorem base_bound (S : Sector M Y U r) (a b : ℝ) (hab : a ≤ b) (hb : b ≤ 2*r)
    (x : X) (i : A) (u : U) :
    (S.layer a b hab hb).base x i u ≤
      30 * (M x).p i * r * (S.w u + (∑ v, S.w v) * S.h u) * (b-a) := by
  have he (v : U) : step a b (S.t₀ v) * S.w v ≤ (S.pad a b hab).D v := by
    by_cases hv : S.w v = 0
    · simp [pad,hv]
    exact mul_le_mul_of_nonneg_right (step_bound hab hb (S.t₀_bound v hv) S.radius) (S.weight v)
  refine ((S.pad a b hab).complete_bound S.R (S.left b)
    (fun (_ : Unit) v => step a b (S.t₀ v) * S.w v)
    (fun _ v => mul_nonneg (step_nonneg hab _) (S.weight v)) (fun _ => he)
    x () i u ((M x).nonneg i) (S.left_le b x i)
    (Finset.sum_nonneg fun j _ => S.left_nonneg b x j) (S.shared_bound x i)).trans_eq ?_
  simp only [Pad.W,Pad.c,pad,← Finset.mul_sum]
  ring

theorem g_change (S : Sector M Y U r) (a b : ℝ) (hab : a ≤ b) (hb : b ≤ 2*r)
    (y : Y) (u : U) {δ : ℝ} (hd : |S.t y u - S.t₀ u| ≤ δ) :
    |(S.layer a b hab hb).g y u - (S.layer a b hab hb).g₀ u| ≤ (b-a)*δ*S.w u := by
  simp only [layer,← sub_mul,abs_mul,abs_of_nonneg (S.weight u)]
  exact mul_le_mul_of_nonneg_right ((step_lipschitz hab _ _).trans
    (mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hab))) (S.weight u)

end Sector
end
end SingleCopyGisin.Svetlichny
