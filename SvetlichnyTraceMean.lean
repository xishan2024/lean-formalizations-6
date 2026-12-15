module

public import SvetlichnyTracePower
public import SvetlichnyDeviation

@[expose] public section

namespace SingleCopyGisin.Svetlichny.RankOne
open scoped Matrix MatrixOrder ComplexOrder BigOperators
open Matrix
noncomputable section

variable {d n : ℕ} {A : Type} [Fintype A] [NeZero d] (M : Frame (Fin d) A)

theorem mean_proj :
    ∑ a, M.sampling.p a • proj (ray (M.row a)) = (d:ℝ)⁻¹ • (1 : Mat d) := by
  ext i j
  simp only [Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,proj,vecMulVec_apply,
    Pi.star_apply,M.isotropic,Matrix.one_apply,Complex.ofReal_inv,Complex.ofReal_natCast]
  rw [div_eq_inv_mul]

theorem mean_value (X : Mat d) :
    M.sampling.mean (fun a => value (ray (M.row a)) X) = (d : ℝ)⁻¹ * X.trace.re := by
  have h := congrArg (fun Y : Mat d => (Y * X).trace.re) (mean_proj M)
  simp only [Finset.sum_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.trace_sum,Complex.re_sum,
    trace_smul,Complex.smul_re,smul_eq_mul] at h
  exact h

def shifted (b : ℝ) (s : Fin n → A) : Mat d :=
  b • (1 : Mat d) + ∑ i, proj (ray (M.row (s i)))

theorem shifted_positive {b : ℝ} (hb : 0 ≤ b) (s : Fin n → A) :
    (shifted M b s).PosSemidef :=
  (PosSemidef.one.smul hb).add (posSemidef_sum _ fun _ _ => positive _)

theorem shifted_lower (b : ℝ) (s : Fin n → A) (u : Ray d) : b ≤ value u (shifted M b s) := by
  rw [shifted,value_add,value_smul,value_one,mul_one]
  exact le_add_of_nonneg_right (nonneg _ (posSemidef_sum _ fun _ _ => positive _))

def factor (d k : ℕ) (b : ℝ) := 1 + ((1+b⁻¹)^k-1)*(d:ℝ)⁻¹

theorem mean_step {b : ℝ} (hb : 0 < b) (k : ℕ) (s : Fin n → A) :
    M.sampling.mean (fun a => ((shifted M b s + proj (ray (M.row a)))^k).trace.re) ≤
      factor d k b * ((shifted M b s)^k).trace.re := by
  let X := shifted M b s
  have h (a) := trace_step (shifted_positive M hb.le s) hb
    (shifted_lower M b s (ray (M.row a))) k
  refine (M.sampling.mono h).trans_eq ?_
  unfold Distribution.mean
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,M.sampling.total,one_mul]
  simp_rw [mul_left_comm (M.sampling.p _) ((1+b⁻¹)^k-1)]
  rw [← Finset.mul_sum]
  have he := mean_value M (X^k)
  unfold Distribution.mean at he
  dsimp [X] at he
  rw [he]
  unfold factor
  ring

theorem mean_power {b : ℝ} (hb : 0 < b) (k n : ℕ) :
    (M.sampling.sample n).mean (fun s => ((shifted M b s)^k).trace.re) ≤
      factor d k b ^ n * (b^k * d) := by
  induction n with
  | zero =>
    have he (s : Fin 0 → A) : ((shifted M b s)^k).trace.re = b^k*d := by
      simp [shifted,smul_pow,trace_smul,-Complex.ofReal_pow,trace_one]
    simp only [he,Distribution.mean_const,pow_zero,one_mul,le_refl]
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => A)
    have hf : 0 ≤ factor d k b := by
      have hx := one_le_pow₀ (show 1 ≤ 1+b⁻¹ by simp [hb.le]) (n := k)
      exact add_nonneg zero_le_one (mul_nonneg (sub_nonneg.mpr hx) (by positivity))
    have h' (a : A) (s : Fin n → A) :
        shifted M b (e (a,s)) = shifted M b s + proj (ray (M.row a)) := by
      simp only [shifted,Fin.sum_univ_succ,e,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ]
      abel
    have hp (a : A) (s : Fin n → A) :
        (M.sampling.sample (n+1)).p (e (a,s)) = M.sampling.p a * (M.sampling.sample n).p s := by
      simp only [Distribution.sample,Fin.prod_univ_succ,e,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ]
    rw [pow_succ',mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left ih hf)
    unfold Distribution.mean
    rw [← e.sum_comp,Fintype.sum_prod_type,Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro s _
    have hh := mul_le_mul_of_nonneg_left (mean_step M hb k s) ((M.sampling.sample n).nonneg s)
    unfold Distribution.mean at hh
    rw [Finset.mul_sum] at hh
    simp only [h',hp]
    convert hh using 1
    · apply Finset.sum_congr rfl
      intro a _
      ring
    · ring

end
end SingleCopyGisin.Svetlichny.RankOne
