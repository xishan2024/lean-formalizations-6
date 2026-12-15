module

public import SvetlichnyAverage

@[expose] public section

namespace SingleCopyGisin.Svetlichny.RankOne
open scoped Matrix MatrixOrder ComplexOrder BigOperators
open Matrix
noncomputable section

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

variable {d : ℕ} (u : Ray d) {X : Mat d}

def proj : Mat d := vecMulVec (star u.val) u.val

def value (X : Mat d) := ((proj u * X).trace).re

theorem positive : (proj u).PosSemidef := posSemidef_vecMulVec_star_self _

theorem unit_trace : (proj u).trace = 1 := by
  rw [proj,trace_vecMulVec]
  have h := congrArg Complex.ofReal u.property
  simpa only [energy,Complex.ofReal_sum,Complex.sq_norm,Complex.normSq_eq_conj_mul_self,
    Complex.ofReal_one,Pi.star_apply,Complex.star_def,dotProduct] using h

theorem sandwich (M : Mat d) : proj u * M * proj u = (proj u * M).trace • proj u := by
  unfold proj
  rw [vecMulVec_mul,vecMulVec_mul_vecMulVec,trace_vecMulVec,vecMulVec_smul]
  rw [dotProduct_comm]

theorem square : proj u * proj u = proj u := by
  simpa only [Matrix.mul_one,unit_trace,one_smul] using sandwich u 1

theorem trace_positive (h : X.PosSemidef) : 0 ≤ (proj u * X).trace := by
  have h' := (h.conjTranspose_mul_mul_same (proj u)).trace_nonneg
  rw [(positive u).isHermitian.eq,trace_mul_cycle,square] at h'
  exact h'

theorem nonneg (h : X.PosSemidef) : 0 ≤ value u X :=
  (Complex.nonneg_iff.mp (trace_positive u h)).1

theorem dominated (h : X.PosSemidef) : value u X ≤ X.trace.re := by
  have h' := (h.conjTranspose_mul_mul_same (1-proj u)).trace_nonneg
  rw [conjTranspose_sub,conjTranspose_one,(positive u).isHermitian.eq,trace_mul_cycle] at h'
  have he : (1-proj u)*(1-proj u) = 1-proj u := by
    rw [sub_mul,Matrix.one_mul,mul_sub,Matrix.mul_one,square,sub_self,sub_zero]
  rw [he,sub_mul,Matrix.one_mul,trace_sub] at h'
  exact sub_nonneg.mp (Complex.nonneg_iff.mp h').1

theorem value_one : value u 1 = 1 := by simp [value,unit_trace]

theorem value_add (A B : Mat d) : value u (A+B) = value u A + value u B := by
  simp [value,mul_add]

theorem value_sub (A B : Mat d) : value u (A-B) = value u A - value u B := by
  simp [value,mul_sub]

theorem value_smul (c : ℝ) (A : Mat d) : value u (c • A) = c * value u A := by
  simp [value,trace_smul]

theorem value_split (A B : Mat d) (h : A.PosSemidef) :
    value u (A*proj u*B) = value u A * value u B := by
  have hi := (Complex.nonneg_iff.mp (trace_positive u h)).2
  simp only [value,← Matrix.mul_assoc,sandwich,Matrix.smul_mul,trace_smul,smul_eq_mul,
    Complex.mul_re,← hi,zero_mul,sub_zero]

theorem quadratic (h : X.PosSemidef) (k : ℕ) (c : ℝ) :
    0 ≤ value u (X^(k+2)) - 2*c*value u (X^(k+1)) + c^2*value u (X^k) := by
  have hp := nonneg u ((h.pow k).conjTranspose_mul_mul_same (X - c • 1))
  rw [conjTranspose_sub,conjTranspose_smul,star_trivial,conjTranspose_one,h.isHermitian.eq,
    sub_mul,Matrix.smul_mul,Matrix.one_mul,← pow_succ',mul_sub,Matrix.mul_smul,Matrix.mul_one,
    sub_mul,Matrix.smul_mul,← pow_succ,← pow_succ] at hp
  simp only [value_sub,value_smul] at hp
  linarith

end
end SingleCopyGisin.Svetlichny.RankOne
