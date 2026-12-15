module

public import ContinuousBraLift

@[expose] public section

namespace SingleCopyGisin.PairPencil
open Matrix SingleCopyGisin.QubitOpening Filter
open scoped Matrix BigOperators

theorem braBloch_trace (u : Fin 2 → ℂ) : (braBloch u).1 =
    (Complex.normSq (u 0) + Complex.normSq (u 1))/2 := by
  unfold braBloch matrixToBloch hermToBloch braOuter
  simp [Complex.star_def,Complex.mul_conj]

theorem braBloch_trace_pos (u : Fin 2 → ℂ) (hu : u ≠ 0) : 0 < (braBloch u).1 := by
  rw [braBloch_trace]
  apply div_pos _ (by norm_num)
  by_contra! h
  have h0 := Complex.normSq_nonneg (u 0)
  have h1 := Complex.normSq_nonneg (u 1)
  have A : Complex.normSq (u 0) = 0 := by linarith
  have B : Complex.normSq (u 1) = 0 := by linarith
  apply hu
  funext i
  fin_cases i
  · exact Complex.normSq_eq_zero.mp A
  · exact Complex.normSq_eq_zero.mp B

theorem braBloch_light (u : Fin 2 → ℂ) : traceLightCone (braBloch u) := by
  apply (bloch_rank_one_det _).mp
  have H i j := congrFun (congrFun (braEntries u) i) j
  have R (w : ℂ) : w*star w = (Complex.normSq w : ℂ) := Complex.mul_conj w
  have hA : (blochToHerm (braBloch u)).1 = Complex.normSq (u 0) := by
    have E : ((blochToHerm (braBloch u)).1 : ℂ) = u 0 * star (u 0) := by
      simpa [hermEntry,braOuter] using H 0 0
    rw [R] at E
    exact Complex.ofReal_injective E
  have hD : (blochToHerm (braBloch u)).2.1 = Complex.normSq (u 1) := by
    have E : ((blochToHerm (braBloch u)).2.1 : ℂ) = u 1 * star (u 1) := by
      simpa [hermEntry,braOuter] using H 1 1
    rw [R] at E
    exact Complex.ofReal_injective E
  have hB : (blochToHerm (braBloch u)).2.2 = u 0*star (u 1) := by
    simpa [hermEntry,braOuter] using H 0 1
  rw [hA,hD,hB,Complex.normSq_mul]
  simp [Complex.star_def]

theorem continuous_braBloch : Continuous braBloch := by
  have H (i j : Fin 2) : Continuous (fun u : Fin 2 → ℂ => u i * star (u j)) :=
    (continuous_apply i).mul (continuous_star.comp (continuous_apply j))
  have C (i j : Fin 2) := Complex.continuous_re.comp (H i j)
  have D (i j : Fin 2) := Complex.continuous_im.comp (H i j)
  unfold braBloch matrixToBloch hermToBloch braOuter
  apply Continuous.prodMk
  · exact (C 0 0 |>.add (C 1 1)).div_const 2
  · apply continuous_pi
    intro i
    fin_cases i
    · exact C 0 1
    · exact D 0 1
    · exact (C 0 0 |>.sub (C 1 1)).div_const 2

noncomputable def targetBlochVector (s : ℝ) (u : Fin 2 → ℂ) : Fin 3 → ℝ :=
  fun j => -(s*((braBloch u).2 j / (braBloch u).1))

theorem continuous_targetBlochVector (s : ℝ) (u : Fin 2 → ℂ) (hu : u ≠ 0) :
    ContinuousAt (targetBlochVector s) u := by
  apply continuousAt_pi.mpr
  intro j
  have A := ((continuous_apply j).comp (continuous_snd.comp continuous_braBloch)).continuousAt (x:=u)
  have B := (continuous_fst.comp continuous_braBloch).continuousAt (x:=u)
  exact (continuousAt_const.mul (A.div B (braBloch_trace_pos u hu).ne')).neg

theorem targetBlochVector_radius (s : ℝ) (u : Fin 2 → ℂ) (hu : u ≠ 0) (hs : 0 < s) :
    blochRadius (targetBlochVector s u) = s := by
  let z := braBloch u
  have hz := (braBloch_trace_pos u hu).ne'
  have H : (∑ j, (z.2 j)^2) = z.1^2 := braBloch_light u
  unfold blochRadius
  have E : (∑ j, (targetBlochVector s u j)^2) = s^2 := by
    change (∑ j, (-(s*(z.2 j/z.1)))^2) = s^2
    simp only [neg_sq,mul_pow,div_pow,← Finset.mul_sum,← Finset.sum_div,H]
    rw [div_self (pow_ne_zero _ hz),mul_one]
  rw [E,Real.sqrt_sq hs.le]

theorem targetBloch_lower_projector (s : ℝ) (u : Fin 2 → ℂ) (hu : u ≠ 0) (hs : 0 < s) :
    lowerBloch (targetBlochVector s u) = ((2*(braBloch u).1)⁻¹ : ℝ) • braBloch u := by
  let z := braBloch u
  have hR := targetBlochVector_radius s u hu hs
  have hZ : z.1 ≠ 0 := (braBloch_trace_pos u hu).ne'
  apply Prod.ext
  · change (1:ℝ)/2 = (2*z.1)⁻¹*z.1
    field_simp [hZ]
  · funext j
    change -targetBlochVector s u j/(2*blochRadius (targetBlochVector s u)) = (2*z.1)⁻¹*z.2 j
    rw [hR]
    change -(-(s*(z.2 j/z.1)))/(2*s) = _
    field_simp [hZ,hs.ne']
    <;> ring

end SingleCopyGisin.PairPencil
#print axioms SingleCopyGisin.PairPencil.targetBloch_lower_projector
