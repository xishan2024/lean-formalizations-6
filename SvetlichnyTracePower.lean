module

public import SvetlichnyRankOne

@[expose] public section

namespace SingleCopyGisin.Svetlichny.RankOne
open scoped Matrix MatrixOrder ComplexOrder BigOperators
open Matrix
noncomputable section

variable {d : ℕ} {u : Ray d} {X : Mat d} {b : ℝ}

theorem advance (h : X.PosSemidef) (hb : 0 ≤ b) (h₁ : b ≤ value u X) (k : ℕ) :
    b * value u (X^k) ≤ value u (X^(k+1)) := by
  induction k with
  | zero => simpa [value_one]
  | succ k ih =>
    have hh := mul_le_mul_of_nonneg_left ih hb
    linarith [quadratic u h k b]

theorem power_lower (h : X.PosSemidef) (hb : 0 ≤ b) (h₁ : b ≤ value u X) (k : ℕ) :
    b^k ≤ value u (X^k) := by
  induction k with
  | zero => simp [value_one]
  | succ k ih =>
    rw [pow_succ']
    exact (mul_le_mul_of_nonneg_left ih hb).trans (advance h hb h₁ k)

theorem positive_power (h : X.PosSemidef) (hb : 0 < b) (h₁ : b ≤ value u X) (k : ℕ) :
    0 < value u (X^k) := (pow_pos hb k).trans_le (power_lower h hb.le h₁ k)

theorem ratios (h : X.PosSemidef) (hb : 0 < b) (h₁ : b ≤ value u X) :
    Monotone (fun k : ℕ => value u (X^(k+1)) / value u (X^k)) := by
  apply monotone_nat_of_le_succ
  intro k
  have hp := positive_power h hb h₁ k
  have hq := positive_power h hb h₁ (k+1)
  rw [div_le_div_iff₀ hp hq]
  have ht := quadratic u h k (value u (X^(k+1)) / value u (X^k))
  field_simp at ht
  linarith

theorem supermul (h : X.PosSemidef) (hb : 0 < b) (h₁ : b ≤ value u X) (j k : ℕ) :
    value u (X^j) * value u (X^k) ≤ value u (X^(j+k)) := by
  induction k with
  | zero => simp [value_one]
  | succ k ih =>
    have hp := positive_power h hb h₁
    have hs := ratios h hb h₁ (show k ≤ j+k by omega)
    rw [div_le_div_iff₀ (hp k) (hp (j+k))] at hs
    apply le_of_mul_le_mul_right _ (hp k)
    rw [Nat.add_succ]
    calc
      _ = value u (X^(k+1)) * (value u (X^j) * value u (X^k)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left ih (hp _).le).trans hs

theorem mixed (h : X.PosSemidef) (hb : 0 < b) (h₁ : b ≤ value u X) (j k : ℕ) :
    value u (X^j * (X+proj u)^k) ≤ (1+b⁻¹)^k * value u (X^(j+k)) := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    have hp : 0 ≤ (1+b⁻¹)^k := by positivity
    have hstep : value u (X^j) * value u (X^k) ≤ b⁻¹ * value u (X^(j+k+1)) :=
      (supermul h hb h₁ _ _).trans ((le_inv_mul_iff₀ hb).mpr (advance h hb.le h₁ _))
    have hj := ih (j+1)
    rw [show j+1+k = j+k+1 by omega] at hj
    have hk := ih 0
    rw [pow_zero,Matrix.one_mul,zero_add] at hk
    rw [pow_succ' (X+proj u),← Matrix.mul_assoc,Matrix.mul_add,Matrix.add_mul,
      value_add,value_split _ _ _ (h.pow j),← pow_succ, ← Nat.add_assoc j k 1,pow_succ (1+b⁻¹)]
    linarith [mul_le_mul_of_nonneg_left hk (nonneg u (h.pow j)),
      mul_le_mul_of_nonneg_left hstep hp]

theorem trace_mixed (h : X.PosSemidef) (hb : 0 < b) (h₁ : b ≤ value u X) (j k : ℕ) :
    ((X+proj u)^k * X^j).trace.re ≤ (X^(j+k)).trace.re +
      ((1+b⁻¹)^k - 1)*value u (X^(j+k)) := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    have hh := mixed h hb h₁ j k
    have hj := ih (j+1)
    rw [show j+1+k = j+k+1 by omega] at hj
    have hs := advance h hb.le h₁ (j+k)
    have hb' := (le_inv_mul_iff₀ hb).mpr hs
    have hg := mul_le_mul_of_nonneg_left hb' (show 0 ≤ (1+b⁻¹)^k by positivity)
    rw [pow_succ (X+proj u),Matrix.mul_assoc,Matrix.add_mul,Matrix.mul_add,← pow_succ' X,
      trace_add,trace_mul_comm ((X+proj u)^k) (proj u * X^j),Matrix.mul_assoc (proj u),
      Complex.add_re,← Nat.add_assoc j k 1,pow_succ (1+b⁻¹)]
    unfold value at *
    linarith

theorem trace_step (h : X.PosSemidef) (hb : 0 < b) (h₁ : b ≤ value u X) (k : ℕ) :
    ((X+proj u)^k).trace.re ≤ (X^k).trace.re + ((1+b⁻¹)^k-1)*value u (X^k) := by
  simpa using trace_mixed h hb h₁ 0 k

end
end SingleCopyGisin.Svetlichny.RankOne
