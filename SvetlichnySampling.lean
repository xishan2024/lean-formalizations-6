module

public import SvetlichnyAverage

@[expose] public section

namespace SingleCopyGisin.Svetlichny
open scoped BigOperators
open HighRank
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

theorem draw [DecidableEq A] (P : Distribution A) (j : Fin n) (b : A) :
    ∑ s, (if s j = b then (P.sample n).p s else 0) = P.p b := by
  classical
  rw [← strategyWeight_marginal (fun _ : Fin n => P.p) (fun _ => P.total) j b]
  unfold wm
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : s j = b <;> simp [h,sample,strategyWeight]

variable (P : ∀ i, Distribution (B i))

def samples (n : ℕ) := independent (B := fun i => Fin n → B i) fun i => (P i).sample n

def select (s : ∀ i, Fin n → B i) (x : I → Fin n) : Config B := fun i => s i (x i)

theorem marginal [∀ i, DecidableEq (B i)] (x : I → Fin n) (b : Config B) :
    ∑ s, (if select s x = b then (samples P n).p s else 0) = (independent P).p b := by
  let f := fun i (s : Fin n → B i) => if s (x i) = b i then ((P i).sample n).p s else 0
  have he : ∏ i, ∑ s, f i s = (independent P).p b := by
    apply Finset.prod_congr rfl
    exact fun i _ => draw _ _ _
  rw [← he,Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : select s x = b
  · rw [ite_eq_left h]
    apply Finset.prod_congr rfl
    intro i _
    have hi : s i (x i) = b i := congrFun h i
    simp [f,hi]
  · rw [ite_eq_right h]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact ite_eq_right hi

theorem unbiased (x : I → Fin n) (g : Config B → ℝ) :
    (samples P n).mean (fun s => g (select s x)) = (independent P).mean g := by
  classical
  unfold mean
  conv_rhs =>
    arg 2
    ext b
    rw [← marginal P x b,Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ (α := Config B))]
  apply Finset.sum_congr rfl
  intro s _
  simp [ite_mul]

theorem exchange (P : Distribution A) (Q : Distribution J) (f : A → J → ℝ) :
    P.mean (fun a => Q.mean (f a)) = Q.mean (fun j => P.mean (fun a => f a j)) := by
  simp only [mean,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem mean_const (P : Distribution A) (c : ℝ) : P.mean (fun _ => c) = c := by
  rw [mean,← Finset.sum_mul,P.total,one_mul]

theorem empirical [NeZero n] (g : Config B → ℝ) :
    (samples P n).mean (fun s => (uniform (I → Fin n)).mean fun x => g (select s x)) =
      (independent P).mean g := by
  rw [exchange (samples P n) _ (fun s x => g (select s x))]
  simp_rw [unbiased,mean_const]

end Distribution
end
end SingleCopyGisin.Svetlichny
