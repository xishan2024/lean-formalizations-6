module

public import SvetlichnySampling

@[expose] public section

namespace SingleCopyGisin.Svetlichny
open scoped BigOperators
noncomputable section

namespace Distribution
variable {I A : Type} [Fintype I] [Fintype A]

def prob (P : Distribution A) (E : A → Prop) : ℝ := by
  classical
  exact P.mean fun a => if E a then 1 else 0

theorem mono (P : Distribution A) {f g : A → ℝ} (h : ∀ a, f a ≤ g a) :
    P.mean f ≤ P.mean g :=
  Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (P.nonneg a)

theorem mean_range (P : Distribution A) {g : A → ℝ} {D : ℝ} (h : ∀ a, 0 ≤ g a ∧ g a ≤ D) :
    0 ≤ P.mean g ∧ P.mean g ≤ D :=
  ⟨(P.mean_const 0).symm.trans_le (P.mono fun a => (h a).1),
    (P.mono fun a => (h a).2).trans_eq (P.mean_const D)⟩

theorem union_bound (P : Distribution A) (E : I → A → Prop) :
    P.prob (fun a => ∃ i, E i a) ≤ ∑ i, P.prob (E i) := by
  classical
  unfold prob mean
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro a _
  have hl (i : I) (_ : i ∈ Finset.univ) :
      0 ≤ P.p a * if E i a then 1 else 0 :=
    mul_nonneg (P.nonneg a) (by split <;> norm_num)
  by_cases h : ∃ i, E i a
  · obtain ⟨i,hi⟩ := h
    simpa [hi,show ∃ j, E j a from ⟨i,hi⟩] using Finset.single_le_sum hl (Finset.mem_univ i)
  · simpa [h] using Finset.sum_nonneg hl

theorem avoid (P : Distribution A) (E : I → A → Prop) (h : ∑ i, P.prob (E i) < 1) :
    ∃ a, ∀ i, ¬ E i a := by
  classical
  by_contra! hn
  have hh := (P.union_bound E).trans_lt h
  have he : P.prob (fun a => ∃ i, E i a) = 1 := by
    unfold prob
    simpa only [hn,ite_true] using P.mean_const 1
  exact hh.ne he

theorem deviation (P : Distribution A) (E : A → Prop) (g : A → ℝ) (w δ D : ℝ)
    (hδ : 0 ≤ δ) (hd : ∀ a, |g a - w| ≤ D) (hg : ∀ a, ¬E a → |g a - w| ≤ δ) :
    |P.mean g - w| ≤ δ + P.prob E * D := by
  classical
  have hmean : P.mean g - w = ∑ a, P.p a * (g a - w) := by
    simp only [mean,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,P.total,one_mul]
  rw [hmean]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have he : δ + P.prob E * D = ∑ a, P.p a * (δ + (if E a then 1 else 0)*D) := by
    simp only [prob,mean,mul_add,Finset.sum_add_distrib,← mul_assoc,← Finset.sum_mul,P.total,one_mul]
  rw [he]
  apply Finset.sum_le_sum
  intro a _
  rw [abs_mul,abs_of_nonneg (P.nonneg a)]
  apply mul_le_mul_of_nonneg_left _ (P.nonneg a)
  by_cases ha : E a
  · simp only [ha,ite_true,one_mul]
    exact (hd a).trans (le_add_of_nonneg_left hδ)
  simpa [ha] using hg a ha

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
  rw [Tests.average_eq]
  exact empirical _ (fun b => score V (F.f i) (outcomeRays M b))

omit [NeZero d] in
theorem Tests.empirical_range (F : Tests S) (V : Encoder (triple d)) (i : R)
    (s : TripleSample d n) :
    0 ≤ empiricalScore V (F.f i) s ∧ empiricalScore V (F.f i) s ≤ (d : ℝ)^3 :=
  mean_range _ fun x => F.score_range V i (select s x)

end
end SingleCopyGisin.Svetlichny
