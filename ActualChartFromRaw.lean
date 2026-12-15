module

public import LowerProjectorChart
public import JointDetContinuation

@[expose] public section

namespace SingleCopyGisin
open scoped Matrix BigOperators
open PairPencil SingleCopyGisin.QubitOpening
variable {n : ℕ}

theorem normalized_dual_bra_projector (u : Fin 2 → ℂ) (U : Basis 2)
    (c : ℂ) (h : ∀ j, star (U.coef j 1) = c*u j)
    (s : Fin 3 → ℝ)
    (hLower : lowerBloch s = ((2*(braBloch (fun i => star (u i))).1)⁻¹ : ℝ) •
       braBloch (fun i => star (u i))) :
    ∀ i j, hermEntry (blochToHerm (lowerBloch s)) i j = U.coef i 1 * star (U.coef j 1) := by
  have hT : 2*(braBloch (fun i => star (u i))).1 = (PairFrame.braNorm u)^2 := by
    rw [braBloch_trace]
    have H0 : Complex.normSq (star (u 0)) = ‖u 0‖^2 := by
      rw [← Complex.sq_norm,norm_star]
    have H1 : Complex.normSq (star (u 1)) = ‖u 1‖^2 := by
      rw [← Complex.sq_norm,norm_star]
    rw [H0,H1]
    unfold PairFrame.braNorm
    rw [Real.sq_sqrt (by positivity)]
    ring
  have H := hermEntry_bloch_smul ((2*(braBloch (fun i => star (u i))).1)⁻¹)
    (braBloch (fun i => star (u i)))
  rw [← hLower,braEntries,hT] at H
  intro i j
  have C := congrFun (congrFun H i) j
  rw [labeled_projector_from_bra U u c h i j]
  rw [C]
  change (((((PairFrame.braNorm u)^2)⁻¹ : ℝ)) : ℂ) * (star (u i)*star (star (u j))) =
    (star (u i)*u j)/(PairFrame.braNorm u : ℂ)^2
  rw [star_star,Complex.ofReal_inv,Complex.ofReal_pow,div_eq_mul_inv,mul_comm]

theorem reducedSecond_of_raw_scale (F : QubitFrame n) (ψ : QubitState n)
    (K : Fin 2 → Fin 2 → Fin 2 → ℂ) (u : Fin 2 → ℂ) (c : ℂ)
    (hPair : ∀ a b, F.pairAmplitude ψ (computationalBasis 2) (computationalBasis 2) a b =
      c*pencilContract K u a b) :
    F.reducedSecond ψ = (Complex.normSq c : ℂ) • reducedContract K u := by
  ext b b'
  simp only [PairFrame.reducedSecond,reducedContract,hPair,Matrix.smul_apply,smul_eq_mul,Fin.sum_univ_two]
  change _ = (Complex.normSq c : ℂ) * (∑ a, pencilContract K u a b * star (pencilContract K u a b'))
  rw [← Complex.mul_conj]
  simp only [Fin.sum_univ_two,StarMul.star_mul,Complex.star_def]
  ring

noncomputable def chartOfRawSecond (F : QubitFrame n) (ψ : QubitState n)
    (K : Fin 2 → Fin 2 → Fin 2 → ℂ) (u : Fin 2 → ℂ) (c : ℂ) (hc : c ≠ 0)
    (hPair : ∀ a b, F.pairAmplitude ψ (computationalBasis 2) (computationalBasis 2) a b =
      c*pencilContract K u a b)
    (hMinor : minor2 (pencilContract K u) ≠ 0)
    (R : Basis 2) (v : Fin 2 → ℂ) (d : ℂ)
    (hV : ∀ j, star (R.coef j 1) = d*v j)
    (hs : (matrixToBloch (reducedContract K u)).2 ≠ 0)
    (hL : lowerBloch (matrixToBloch (reducedContract K u)).2 =
      ((2*(braBloch (fun i => star (v i))).1)⁻¹ : ℝ) • braBloch (fun i => star (v i))) :
    PairSchmidtChart F (born ψ) := by
  let m := matrixToBloch (reducedContract K u)
  have hm : (hermEntry (blochToHerm m) : Mat2) = reducedContract K u := by
    apply hermEntry_of_matrixToBloch
    rw [← reducedContract_identity]
    exact reduced_matrix_hermitian K _ (braOuter_hermitian u)
  have hp : (F.reducedSecond ψ).det ≠ 0 := by
    apply F.reducedSecond_det_nezero
    erw [Matrix.det_fin_two]
    simp only [hPair]
    rw [show c*pencilContract K u 0 0*(c*pencilContract K u 1 1)-
      c*pencilContract K u 0 1*(c*pencilContract K u 1 0) =
      c^2*minor2 (pencilContract K u) by simp [minor2];ring]
    exact mul_ne_zero (pow_ne_zero 2 hc) hMinor
  exact F.chartOfLowerBlochSecond ψ R m.1 m.2 hs (Complex.normSq c) (Complex.normSq_pos.mpr hc)
    (by rw [reducedSecond_of_raw_scale F ψ K u c hPair]; change _ = _ • (hermEntry (blochToHerm m) : Mat2); rw [hm]; rfl) hp
    (normalized_dual_bra_projector v R d hV m.2 hL)

@[simp] theorem chartOfRawSecond_right (F : QubitFrame n) (ψ : QubitState n)
    (K : Fin 2 → Fin 2 → Fin 2 → ℂ) (u : Fin 2 → ℂ) (c : ℂ) (hc : c ≠ 0)
    (hPair : ∀ a b, F.pairAmplitude ψ (computationalBasis 2) (computationalBasis 2) a b =
      c*pencilContract K u a b)
    (hMinor : minor2 (pencilContract K u) ≠ 0)
    (R : Basis 2) (v : Fin 2 → ℂ) (d : ℂ)
    (hV : ∀ j, star (R.coef j 1) = d*v j)
    (hs : (matrixToBloch (reducedContract K u)).2 ≠ 0)
    (hL : lowerBloch (matrixToBloch (reducedContract K u)).2 =
      ((2*(braBloch (fun i => star (v i))).1)⁻¹ : ℝ) • braBloch (fun i => star (v i))) :
    (chartOfRawSecond F ψ K u c hc hPair hMinor R v d hV hs hL).right = R := rfl

end SingleCopyGisin
#print axioms SingleCopyGisin.chartOfRawSecond
