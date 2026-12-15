module

public import SvetlichnyDeviation

@[expose] public section

namespace SingleCopyGisin.Svetlichny
open scoped BigOperators
noncomputable section

namespace Distribution
variable {A : Type} [Fintype A] (P : Distribution A)

theorem mean_sub (f g : A → ℝ) :
    P.mean (fun a => f a-g a) = P.mean f - P.mean g := by
  simp only [mean,mul_sub,Finset.sum_sub_distrib]

theorem mean_add (f g : A → ℝ) :
    P.mean (fun a => f a+g a) = P.mean f + P.mean g := by
  simp only [mean,mul_add,Finset.sum_add_distrib]

theorem mean_mul (c : ℝ) (f : A → ℝ) : P.mean (fun a => c * f a) = c * P.mean f := by
  simp only [mean,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem mean_abs (f : A → ℝ) : |P.mean f| ≤ P.mean (fun a => |f a|) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  apply Finset.sum_congr rfl
  intro a _
  rw [abs_mul,abs_of_nonneg (P.nonneg a)]

theorem mean_le (f : A → ℝ) (b : ℝ) (h : ∀ a, f a ≤ b) : P.mean f ≤ b :=
  (P.mono h).trans_eq (P.mean_const b)

theorem mean_lipschitz {f g : A → ℝ} {b : ℝ} (h : ∀ a, |f a - g a| ≤ b) :
    |P.mean f - P.mean g| ≤ b := by
  rw [← P.mean_sub]
  exact (P.mean_abs _).trans (P.mean_le _ _ h)

theorem mean_sq (f : A → ℝ) : (P.mean f)^2 ≤ P.mean (fun a => f a ^ 2) := by
  have h : 0 ≤ P.mean (fun a => (f a - P.mean f)^2) :=
    Finset.sum_nonneg fun a _ => mul_nonneg (P.nonneg a) (sq_nonneg _)
  simp_rw [show ∀ a, (f a - P.mean f)^2 = f a^2 - (2*P.mean f)*f a + (P.mean f)^2
    from fun a => by ring] at h
  rw [mean_add,mean_sub,mean_mul,mean_const] at h
  linarith

theorem head_mean {n : ℕ} (f : (Fin (n+1) → A) → ℝ) :
    (P.sample (n+1)).mean f = (P.sample n).mean
      (fun s => P.mean fun a => f (Fin.cons a s)) := by
  let e := Fin.consEquiv (fun _ : Fin (n+1) => A)
  unfold mean
  rw [← e.sum_comp,Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  change (∏ j, P.p ((Fin.cons a s : Fin (n+1) → A) j)) * f (Fin.cons a s) = _
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,sample]
  ring

theorem mgf_one (f : A → ℝ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hf : ∀ a b, |f a - f b| ≤ 1) :
    P.mean (fun a => Real.exp (t * (P.mean f - f a))) ≤ Real.exp (t^2) := by
  have h (a) : |t * (P.mean f - f a)| ≤ t := by
    have hd := P.mean_lipschitz (f := f) (g := fun _ => f a) (fun b => hf b a)
    rw [P.mean_const] at hd
    rw [abs_mul,abs_of_nonneg ht]
    exact mul_le_of_le_one_right ht hd
  have hb (a) : Real.exp (t * (P.mean f - f a)) ≤ t^2 + 1 + t * (P.mean f - f a) := by
    have hl := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le ((h a).trans ht'))).2
    have hs := pow_le_pow_left₀ (abs_nonneg _) (h a) 2
    rw [sq_abs] at hs
    linarith
  refine (P.mono hb).trans ?_
  rw [mean_add,mean_mul,mean_sub,mean_const,mean_const,sub_self,mul_zero,add_zero]
  exact Real.add_one_le_exp _

end Distribution

namespace Cube
variable {A : Type} [DecidableEq A] {n : ℕ}

def distance (x y : Fin n → A) : ℝ := ∑ i, if x i = y i then 0 else 1

theorem self (x : Fin n → A) : distance x x = 0 := by simp [distance]

theorem nonneg (x y : Fin n → A) : 0 ≤ distance x y :=
  Finset.sum_nonneg fun _ _ => by split <;> norm_num

theorem triangle (x y z : Fin n → A) : distance x z ≤ distance x y + distance y z := by
  unfold distance
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  split_ifs <;> norm_num
  all_goals grind

theorem cons (x y : Fin n → A) (a b : A) :
    distance (Fin.cons a x) (Fin.cons b y) = (if a = b then 0 else 1) + distance x y := by
  simp only [distance,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]

theorem mgf [Fintype A] (P : Distribution A) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (f : (Fin n → A) → ℝ) (hf : ∀ x y, |f x - f y| ≤ distance x y) :
    (P.sample n).mean (fun x => Real.exp (t * ((P.sample n).mean f - f x))) ≤
      Real.exp (n*t^2) := by
  induction n with
  | zero =>
    have he (x : Fin 0 → A) : (P.sample 0).mean f = f x := by
      conv_rhs => rw [← (P.sample 0).mean_const (f x)]
      exact congrArg _ (funext fun y => congrArg f (Subsingleton.elim y x))
    simp only [Nat.cast_zero,zero_mul,Real.exp_zero]
    apply Distribution.mean_le
    intro x
    simp [he x]
  | succ n ih =>
    let g := fun x : Fin n → A => P.mean fun a => f (Fin.cons a x)
    have hg (x y) : |g x - g y| ≤ distance x y := by
      apply P.mean_lipschitz
      intro a
      simpa only [cons,ite_true,zero_add] using hf (Fin.cons a x) (Fin.cons a y)
    have hb (s : Fin n → A) :
        P.mean (fun a => Real.exp (t*((P.sample n).mean g - f (Fin.cons a s)))) ≤
          Real.exp (t^2) * Real.exp (t*((P.sample n).mean g-g s)) := by
      have hl (a b) : |f (Fin.cons a s) - f (Fin.cons b s)| ≤ 1 := by
        refine (hf _ _).trans ?_
        rw [cons,self,add_zero]
        split <;> norm_num
      rw [mul_comm]
      apply le_trans _ (mul_le_mul_of_nonneg_left (P.mgf_one _ ht ht' hl) (Real.exp_pos _).le)
      rw [← P.mean_mul]
      apply P.mono
      intro a
      rw [← Real.exp_add]
      change _ ≤ Real.exp (t * ((P.sample n).mean g - g s) + t * (g s - f (Fin.cons a s)))
      exact le_of_eq (congrArg Real.exp (by ring))
    rw [P.head_mean f,P.head_mean]
    refine ((P.sample n).mono hb).trans ?_
    rw [Distribution.mean_mul,Nat.cast_succ,add_mul,one_mul,Real.exp_add,mul_comm]
    exact mul_le_mul_of_nonneg_right (ih g hg) (Real.exp_pos _).le

end Cube
end
end SingleCopyGisin.Svetlichny
