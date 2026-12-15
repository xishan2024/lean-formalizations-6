module

public import TaggedFrameScaling
public import BlochLowerEig

@[expose] public section

namespace SingleCopyGisin
open scoped BigOperators Matrix ComplexOrder
variable {n : ℕ}

theorem physical_basis_left_matrix (V : Basis 2) :
    (Matrix.of V.coef)ᴴ * Matrix.of V.coef = 1 := by
  ext i j
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using V.inner i j

theorem physical_basis_right_matrix (V : Basis 2) :
    Matrix.of V.coef * (Matrix.of V.coef)ᴴ = 1 := by
  exact mul_eq_one_comm.mp (physical_basis_left_matrix V)

theorem physical_basis_det_nezero (V : Basis 2) : (Matrix.of V.coef).det ≠ 0 := by
  have H := congrArg Matrix.det (physical_basis_left_matrix V)
  rw [Matrix.det_mul,Matrix.det_one] at H
  intro h
  rw [h,mul_zero] at H
  exact zero_ne_one H

/-- Labeled physical projector is independent of the exact orthonormal
    completion, the phase of column 1, and scaling of the prescribed ray. -/
theorem labeled_projector_from_bra (U : Basis 2) (u : Fin 2 → ℂ) (c : ℂ)
    (h : ∀ j, star (U.coef j 1) = c * u j) :
    ∀ i j, U.coef i 1 * star (U.coef j 1) =
      (star (u i) * u j) / (PairFrame.braNorm u : ℂ)^2 := by
  have hN : (‖u 0‖^2 + ‖u 1‖^2) * ‖c‖^2 = 1 := by
    have H := U.inner 1 1
    simp only [Fin.sum_univ_two, if_true, eq7_normsq_mul] at H
    have HH : ‖U.coef 0 1‖^2 + ‖U.coef 1 1‖^2 = 1 := by exact_mod_cast H
    have hnorm (j : Fin 2) : ‖U.coef j 1‖ = ‖c‖ * ‖u j‖ := by
      simpa only [norm_star,norm_mul] using congrArg norm (h j)
    rw [hnorm 0,hnorm 1] at HH
    nlinarith only [HH]
  have nSq : (PairFrame.braNorm u)^2 = ‖u 0‖^2 + ‖u 1‖^2 := Real.sq_sqrt (by positivity)
  have H : ((PairFrame.braNorm u : ℂ)^2) * (star c * c) = 1 := by
    rw [eq7_normsq_mul,← Complex.ofReal_pow,← Complex.ofReal_mul,nSq,hN,Complex.ofReal_one]
  have hc : (PairFrame.braNorm u : ℂ)^2 ≠ 0 := fun Z => by rw [Z,zero_mul] at H; exact zero_ne_one H
  intro i j
  have Hc := congrArg star (h i)
  simp only [star_star,star_mul] at Hc
  rw [Hc,h j,eq_div_iff hc]
  calc
    _ = ((PairFrame.braNorm u : ℂ)^2 * (star c * c)) * (star (u i) * u j) := by ring
    _ = _ := by rw [H,one_mul]

theorem labeled_projectors_equal_of_same_bra (U V : Basis 2) (u : Fin 2 → ℂ)
    (c d : ℂ) (hU : ∀ j, star (U.coef j 1) = c * u j)
    (hV : ∀ j, star (V.coef j 1) = d * u j) :
    ∀ i j, U.coef i 1 * star (U.coef j 1) = V.coef i 1 * star (V.coef j 1) := by
  intro i j
  exact (labeled_projector_from_bra U u c hU i j).trans
    (labeled_projector_from_bra V u d hV i j).symm

/-- Hermitian two-dimensional change of basis with a specified eigenvector
    in column 1. The other diagonal entry is forced by the trace. -/
theorem diagonalize_hermitian_with_column_one (A : Matrix (Fin 2) (Fin 2) ℂ)
    (V : Basis 2) (l r : ℝ) (hA : A.IsHermitian) (htrace : A.trace = (r+l : ℝ))
    (hEig : ∀ i, (∑ j, A i j * V.coef j 1) = (l : ℂ) * V.coef i 1) :
    (Matrix.of V.coef)ᴴ * A * Matrix.of V.coef =
      Matrix.diagonal (fun j : Fin 2 => (if j = 1 then l else r : ℂ)) := by
  let B := (Matrix.of V.coef)ᴴ * A * Matrix.of V.coef
  have hB : B.IsHermitian := by
    change Bᴴ = B
    dsimp [B]
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose,hA.eq, Matrix.mul_assoc]
  have Hcol (i : Fin 2) : B i 1 = if i = 1 then (l : ℂ) else 0 := by
    dsimp only [B]
    rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.of_apply,hEig]
    simp_rw [show ∀ j : Fin 2, star (V.coef j i) * ((l : ℂ)*V.coef j 1) =
        (l : ℂ)*(star (V.coef j i)*V.coef j 1) by intro j; ring]
    rw [← Finset.mul_sum,V.inner]
    split <;> simp
  have h10 : B 1 0 = 0 := by
    have H := congrFun (congrFun hB.eq 1) 0
    change star (B 0 1) = B 1 0 at H
    rw [Hcol 0] at H
    simpa using H.symm
  have hTraceB : B.trace = A.trace := by
    dsimp only [B]
    rw [Matrix.mul_assoc,Matrix.trace_mul_comm,Matrix.mul_assoc,physical_basis_right_matrix,mul_one]
  have h00 : B 0 0 = (r : ℂ) := by
    rw [Matrix.trace,Fin.sum_univ_two] at hTraceB
    change B 0 0 + B 1 1 = A.trace at hTraceB
    rw [Hcol 1,if_pos rfl,htrace,Complex.ofReal_add] at hTraceB
    exact add_right_cancel hTraceB
  change B = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.diagonal_apply,Hcol,h10,h00]

/-- Rank-one lower projector relation forces the specified column itself
    to be the lower eigenvector; no phase or complement choice is needed. -/
theorem projector_relation_gives_column_one (A : Matrix (Fin 2) (Fin 2) ℂ)
    (V : Basis 2) (l : ℝ)
    (h : ∀ i j : Fin 2, (∑ k, A i k * (V.coef k 1 * star (V.coef j 1))) =
      (l : ℂ)*(V.coef i 1 * star (V.coef j 1))) :
    ∀ i, (∑ j, A i j * V.coef j 1) = (l : ℂ) * V.coef i 1 := by
  have existsCol : ∃ k : Fin 2, V.coef k 1 ≠ 0 := by
    by_contra! hh
    have H := V.inner 1 1
    simp [hh] at H
  obtain ⟨k,hk⟩ := existsCol
  intro i
  have H := h i k
  simp_rw [← mul_assoc,← Finset.sum_mul] at H
  exact mul_right_cancel₀ (star_ne_zero.mpr hk) H

namespace PairFrame
theorem reducedSecond_posSemidef (F : QubitFrame n) (ψ : QubitState n) :
    (F.reducedSecond ψ).PosSemidef := by
  let T : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of
    (fun a b => F.pairAmplitude ψ (computationalBasis 2) (computationalBasis 2) a b)
  have hF : F.reducedSecond ψ = Tᵀ * Tᵀᴴ := by
    ext i j; simp [reducedSecond,T,Matrix.mul_apply,Matrix.conjTranspose_apply]
  rw [hF]
  exact Matrix.posSemidef_self_mul_conjTranspose Tᵀ

theorem reducedSecond_det_nezero (F : QubitFrame n) (ψ : QubitState n)
    (h : Matrix.det (fun a b => F.pairAmplitude ψ (computationalBasis 2)
      (computationalBasis 2) a b) ≠ 0) : (F.reducedSecond ψ).det ≠ 0 := by
  let T : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of
    (fun a b => F.pairAmplitude ψ (computationalBasis 2) (computationalBasis 2) a b)
  have hF : F.reducedSecond ψ = Tᵀ * Tᵀᴴ := by
    ext i j; simp [reducedSecond,T,Matrix.mul_apply,Matrix.conjTranspose_apply]
  rw [hF,Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_transpose]
  exact mul_ne_zero h (star_ne_zero.mpr h)

theorem lower_weight_positive_from_det (F : QubitFrame n) (ψ : QubitState n) (R : Basis 2)
    (p : Fin 2 → ℝ)
    (hd : (F.reducedSecond ψ).det ≠ 0)
    (H : (Matrix.of R.coef)ᴴ * F.reducedSecond ψ * Matrix.of R.coef =
       Matrix.diagonal (fun i => (p i : ℂ))) : 0 < p 1 := by
  have hP := (F.reducedSecond_posSemidef ψ).conjTranspose_mul_mul_same (Matrix.of R.coef)
  rw [H, Matrix.posSemidef_diagonal_iff] at hP
  have h1 : 0 ≤ p 1 := by exact_mod_cast hP 1
  refine lt_of_le_of_ne h1 ?_
  intro hzero
  have hdet := congrArg Matrix.det H
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_conjTranspose,Matrix.det_diagonal,Fin.prod_univ_two,
    ← hzero,Complex.ofReal_zero,mul_zero] at hdet
  exact (mul_ne_zero (mul_ne_zero (star_ne_zero.mpr (physical_basis_det_nezero R)) hd)
    (physical_basis_det_nezero R)) hdet

end PairFrame

open PairPencil
/-- A reduced Bloch vector's lower projector may be supplied in any
    particular physical ordered basis, with the selected label 1. -/
theorem lower_bloch_projector_in_specified_basis (r : ℝ) (s : Fin 3 → ℝ) (hs : s ≠ 0)
    (R : Basis 2)
    (hR : ∀ i j, hermEntry (blochToHerm (lowerBloch s)) i j =
      R.coef i 1 * star (R.coef j 1)) :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of (hermEntry (blochToHerm (r,s)))
    (Matrix.of R.coef)ᴴ * A * Matrix.of R.coef =
      Matrix.diagonal (fun j : Fin 2 => if j = 1 then ((r-blochRadius s : ℝ) : ℂ)
        else ((r+blochRadius s : ℝ) : ℂ)) := by
  intro A
  have HT : A.trace = ((r+blochRadius s)+(r-blochRadius s) : ℝ) := by
    simp only [A,Matrix.trace,Fin.sum_univ_two,Matrix.diag_apply,Matrix.of_apply]
    norm_num [hermEntry,blochToHerm,Fin.sum_univ_two,show (0:Fin 2) ≠ 1 by decide]
  have HA : A.IsHermitian := by
    change Aᴴ = A
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Matrix.conjTranspose_apply, hermEntry,blochToHerm]
  have H := lower_bloch_eigen_relation r s hs
  simp_rw [hR] at H
  have Hcol := projector_relation_gives_column_one A R (r-blochRadius s) H
  simpa only [apply_ite Complex.ofReal] using
    diagonalize_hermitian_with_column_one A R (r-blochRadius s) (r+blochRadius s) HA HT Hcol

namespace PairFrame
/-- Package a geometric output Bloch ray together with its positive
    scaling to the actual finite-table physical chart. -/
noncomputable def chartOfLowerBlochSecond
    (F : QubitFrame n) (ψ : QubitState n) (R : Basis 2)
    (r : ℝ) (s : Fin 3 → ℝ) (hs : s ≠ 0) (scale : ℝ) (hscale : 0 < scale)
    (hPhysical : F.reducedSecond ψ = (scale : ℂ) • Matrix.of (hermEntry (blochToHerm (r,s))))
    (hDet : (F.reducedSecond ψ).det ≠ 0)
    (hR : ∀ i j, hermEntry (blochToHerm (lowerBloch s)) i j =
      R.coef i 1 * star (R.coef j 1)) : PairSchmidtChart F (born ψ) := by
  let p : Fin 2 → ℝ := fun i => scale * (if i = 1 then r-blochRadius s else r+blochRadius s)
  have hDiag : (Matrix.of R.coef)ᴴ * F.reducedSecond ψ * Matrix.of R.coef =
       Matrix.diagonal (fun i => (p i : ℂ)) := by
    rw [hPhysical, Matrix.mul_smul,Matrix.smul_mul]
    erw [lower_bloch_projector_in_specified_basis r s hs R hR]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [p,Matrix.diagonal_apply]
  apply F.chartOfReducedSecond ψ R p (F.lower_weight_positive_from_det ψ R p hDet hDiag) _ hDiag
  simp only [p,if_pos rfl,if_true,if_neg (by decide : (0 : Fin 2) ≠ 1)]
  exact mul_le_mul_of_nonneg_left (by linarith [blochRadius_pos hs]) hscale.le

@[simp] theorem chartOfLowerBlochSecond_right
    (F : QubitFrame n) (ψ : QubitState n) (R : Basis 2)
    (r : ℝ) (s : Fin 3 → ℝ) (hs : s ≠ 0) (scale : ℝ) (hscale : 0 < scale)
    (hPhysical : F.reducedSecond ψ = (scale : ℂ) • Matrix.of (hermEntry (blochToHerm (r,s))))
    (hDet : (F.reducedSecond ψ).det ≠ 0)
    (hR : ∀ i j, hermEntry (blochToHerm (lowerBloch s)) i j =
      R.coef i 1 * star (R.coef j 1)) :
    (F.chartOfLowerBlochSecond ψ R r s hs scale hscale hPhysical hDet hR).right = R := rfl

noncomputable def chartOfLowerBlochFirst
    (F : QubitFrame n) (ψ : QubitState n) (L : Basis 2)
    (r : ℝ) (s : Fin 3 → ℝ) (hs : s ≠ 0) (scale : ℝ) (hscale : 0 < scale)
    (hPhysical : F.reducedFirst ψ = (scale : ℂ) • Matrix.of (hermEntry (blochToHerm (r,s))))
    (hDet : (F.reducedFirst ψ).det ≠ 0)
    (hL : ∀ i j, hermEntry (blochToHerm (lowerBloch s)) i j =
      L.coef i 1 * star (L.coef j 1)) : PairSchmidtChart F (born ψ) :=
  F.flipSchmidtChart
    (F.flipFrame.chartOfLowerBlochSecond ψ L r s hs scale hscale hPhysical hDet hL)

@[simp] theorem chartOfLowerBlochFirst_left
    (F : QubitFrame n) (ψ : QubitState n) (L : Basis 2)
    (r : ℝ) (s : Fin 3 → ℝ) (hs : s ≠ 0) (scale : ℝ) (hscale : 0 < scale)
    (hPhysical : F.reducedFirst ψ = (scale : ℂ) • Matrix.of (hermEntry (blochToHerm (r,s))))
    (hDet : (F.reducedFirst ψ).det ≠ 0)
    (hL : ∀ i j, hermEntry (blochToHerm (lowerBloch s)) i j =
      L.coef i 1 * star (L.coef j 1)) :
    (F.chartOfLowerBlochFirst ψ L r s hs scale hscale hPhysical hDet hL).left = L := rfl
end PairFrame

end SingleCopyGisin

#print axioms SingleCopyGisin.lower_bloch_projector_in_specified_basis
#print axioms SingleCopyGisin.PairFrame.lower_weight_positive_from_det

#print axioms SingleCopyGisin.PairFrame.chartOfLowerBlochSecond

#print axioms SingleCopyGisin.labeled_projector_from_bra
