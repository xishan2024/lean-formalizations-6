module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Tactic

@[expose] public section

open scoped BigOperators
namespace SingleCopyGisin

def ghzNormSq (N k : ℝ) := (N-k)^2+k^2

theorem ghz_normsq_lower (N k : ℝ) : N^2/2 ≤ ghzNormSq N k := by
  unfold ghzNormSq
  linarith [sq_nonneg (N-2*k)]

theorem ghz_step_det (N k : ℝ) :
    (N-k)*(k+1)-k*(N-(k+1)) = N := by ring

noncomputable def ghzUnit (N k : ℝ) : ℝ × ℝ :=
  ((N-k)/Real.sqrt (ghzNormSq N k), k/Real.sqrt (ghzNormSq N k))

def ghzDet (u v : ℝ × ℝ) := u.1*v.2-u.2*v.1

theorem ghz_normsq_pos {N : ℝ} (h : 0 < N) (k : ℝ) : 0 < ghzNormSq N k := by
  have h' : 0 < N^2/2 := by positivity
  exact h'.trans_le (ghz_normsq_lower N k)

theorem ghz_unit_norm {N : ℝ} (h : 0 < N) (k : ℝ) :
    (ghzUnit N k).1^2+(ghzUnit N k).2^2=1 := by
  have hp := ghz_normsq_pos h k
  unfold ghzUnit
  dsimp
  rw [div_pow,div_pow,Real.sq_sqrt hp.le,← add_div]
  exact div_self hp.ne'

theorem ghz_unit_endpoints {N : ℝ} (h : 0 < N) :
    ghzUnit N 0 = (1,0) ∧ ghzUnit N N = (0,1) := by
  simp [ghzUnit,ghzNormSq,Real.sqrt_sq_eq_abs,abs_of_pos h,div_self h.ne']

theorem ghz_unit_step_sq {N : ℝ} (h : 0 < N) (k : ℝ) :
    (ghzDet (ghzUnit N k) (ghzUnit N (k+1)))^2 =
      N^2/(ghzNormSq N k*ghzNormSq N (k+1)) := by
  have h₀ := ghz_normsq_pos h k
  have h₁ := ghz_normsq_pos h (k+1)
  unfold ghzUnit ghzDet
  dsimp
  rw [div_mul_div_comm,div_mul_div_comm,← sub_div,ghz_step_det,div_pow,
    mul_pow,Real.sq_sqrt h₀.le,Real.sq_sqrt h₁.le]

theorem ghz_unit_cost_upper {N q : ℝ} (hN : 0 < N) (hq : 0 ≤ q) (k : ℝ) :
    q*(ghzDet (ghzUnit N k) (ghzUnit N (k+1)))^2 ≤ 4*q/N^2 := by
  rw [ghz_unit_step_sq hN]
  have hn : 0 < N^2 := by positivity
  have hp := ghz_normsq_pos hN k
  have hp' := ghz_normsq_pos hN (k+1)
  have hm := mul_le_mul (ghz_normsq_lower N k) (ghz_normsq_lower N (k+1))
    (show 0 ≤ N^2/2 by positivity) hp.le
  rw [← mul_div_assoc,div_le_div_iff₀ (mul_pos hp hp') hn]
  have hm' := mul_le_mul_of_nonneg_left hm (show 0 ≤ 4*q by positivity)
  linarith

theorem ghz_algebraic_star_cost {q : ℝ} (hq : 0 < q) (s : ℕ)
    (c : Fin s → ℕ → ℝ)
    (h : ∀ j k, c j k ≤ q*(ghzDet (ghzUnit (4*(s:ℝ)+1) k)
      (ghzUnit (4*(s:ℝ)+1) (k+1)))^2) :
    (∑ j, ∑ k ∈ Finset.range (4*s+1), c j k) < q := by
  let N : ℝ := 4*(s:ℝ)+1
  have hN : 0 < N := by dsimp [N]; positivity
  have hn : ((4*s+1:ℕ):ℝ)=N := by push_cast; rfl
  calc
    _ ≤ ∑ _j : Fin s, ∑ _k ∈ Finset.range (4*s+1), 4*q/N^2 := by
      exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ =>
        (h j k).trans (ghz_unit_cost_upper hN hq.le _)
    _ = (s:ℝ)*N*(4*q/N^2) := by
      simp [hn,mul_assoc]
    _ < q := by
      have hn2 : 0 < N^2 := by positivity
      rw [mul_assoc (s:ℝ) N, ← mul_div_assoc, ← mul_div_assoc,div_lt_iff₀ hn2]
      have hsub : 0 < q*N := mul_pos hq hN
      have hdiff : q*N^2-(s:ℝ)*N*(4*q) = q*N := by dsimp [N]; ring
      linarith

#print axioms ghz_algebraic_star_cost
noncomputable def ghzMatched (a b : ℂ) (u : ℝ × ℝ) : ℂ × ℂ :=
  (a / (‖a‖ : ℂ) * u.1, b / (‖b‖ : ℂ) * u.2)

def ghzPairAmp (a b : ℂ) (u : ℂ × ℂ) (v : ℝ × ℝ) : ℂ :=
  star u.1 * (v.1 : ℂ) * a + star u.2 * (v.2 : ℂ) * b

theorem ghz_one_phase (a : ℂ) (ha : a ≠ 0) (u v : ℝ) :
    star (a / (‖a‖ : ℂ) * (u : ℂ)) * (v : ℂ) * a =
      ((‖a‖ * (u * v) : ℝ) : ℂ) := by
  have hn : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr ha)
  have hs : star a * a = ((‖a‖^2 : ℝ) : ℂ) := by
    rw [Complex.sq_norm, mul_comm]
    exact Complex.mul_conj a
  rw [star_mul,star_div₀]
  simp only [Complex.star_def, Complex.conj_ofReal] at *
  push_cast at hs ⊢
  field_simp
  linear_combination (u : ℂ)*(v : ℂ)*hs

theorem ghz_matched_pair_amp (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : ‖a‖ = ‖b‖) (u v : ℝ × ℝ) :
    ghzPairAmp a b (ghzMatched a b u) v =
      ((‖a‖ * (u.1*v.1+u.2*v.2) : ℝ) : ℂ) := by
  unfold ghzPairAmp ghzMatched
  dsimp
  have h₁ := ghz_one_phase a ha u.1 v.1
  have h₂ := ghz_one_phase b hb u.2 v.2
  simp only [Complex.star_def] at h₁ h₂
  rw [h₁,h₂,← hab]
  push_cast
  ring

def ghzPerp (u : ℝ × ℝ) : ℝ × ℝ := (-u.2,u.1)

theorem ghz_matched_pair_cost (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : ‖a‖ = ‖b‖) (u v : ℝ × ℝ) :
    ‖ghzPairAmp a b (ghzMatched a b u) (ghzPerp v)‖^2 =
      ‖a‖^2 * (ghzDet u v)^2 := by
  rw [ghz_matched_pair_amp a b ha hb hab]
  simp only [ghzPerp,Complex.norm_real,Real.norm_eq_abs,sq_abs,ghzDet]
  ring

theorem ghz_matched_pair_zero (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : ‖a‖ = ‖b‖) (u : ℝ × ℝ) :
    ghzPairAmp a b (ghzMatched a b (ghzPerp u)) u = 0 := by
  rw [ghz_matched_pair_amp a b ha hb hab]
  simp [ghzPerp,mul_comm u.1 u.2]

#print axioms ghz_matched_pair_cost
#print axioms ghz_matched_pair_zero
end SingleCopyGisin

