module

public import AutomaticSimplePatch
public import SingleCopyGisin

@[expose] public section

namespace SingleCopyGisin.PairPencil
open scoped BigOperators Matrix

noncomputable def rootRayLength (A : Fin 2 → Fin 2 → ℂ) (j : Fin 2) : ℝ :=
  Real.sqrt (∑ k, Complex.normSq (A j k))

theorem gram_diagonal_real (A : Fin 2 → Fin 2 → ℂ) (j : Fin 2) :
    gram A j j = (↑(∑ k, Complex.normSq (A j k)) : ℂ) := by
  simp only [gram,Complex.ofReal_sum,Complex.star_def,Complex.mul_conj]

theorem rootRayLength_pos (A : Fin 2 → Fin 2 → ℂ) (h : ∀ j, gram A j j ≠ 0)
    (j : Fin 2) : 0 < rootRayLength A j := by
  apply Real.sqrt_pos.mpr
  apply lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
  intro hz
  apply h j
  rw [gram_diagonal_real,← hz,Complex.ofReal_zero]

theorem orthogonal_normalized_root_frame (A : Fin 2 → Fin 2 → ℂ)
    (h₀ : ∀ j, gram A j j ≠ 0) (h₁ : gram A 0 1 = 0) :
    ∃ V : SingleCopyGisin.Basis 2, ∀ b j,
      (∑ k, star (V.coef k b) * A j k) = if b = j then (rootRayLength A j : ℂ) else 0 := by
  have hG (i j : Fin 2) : gram A j i =
      if i=j then (rootRayLength A j : ℂ)^2 else 0 := by
    by_cases h : i=j
    · subst j
      rw [if_pos rfl,gram_diagonal_real]
      exact_mod_cast (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)).symm
    · rw [if_neg h]
      have hc : gram A 1 0 = star (gram A 0 1) := by
        simp only [gram,star_sum,star_mul,star_star]
      fin_cases i <;> fin_cases j <;> simp_all
  let V (k j : Fin 2) : ℂ := A j k / (rootRayLength A j : ℂ)
  have Hv (i j : Fin 2) :
      (∑ k, star (V k i) * A j k) = if i=j then (rootRayLength A j : ℂ) else 0 := by
    have hi : (rootRayLength A i : ℂ) ≠ 0 := by exact_mod_cast (rootRayLength_pos A h₀ i).ne'
    have H : (∑ k, star (V k i) * A j k) = gram A j i / (rootRayLength A i : ℂ) := by
      unfold gram
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k _
      simp only [V,star_div₀,Complex.star_def,Complex.conj_ofReal]
      ring
    rw [H,hG]
    by_cases he : i=j
    · subst j
      rw [if_pos rfl,if_pos rfl,pow_two,mul_div_cancel_right₀ _ hi]
    · simp [he]
  refine ⟨⟨V,?_⟩, Hv⟩
  intro i j
  change (∑ k, star (V k i) * V k j) = _
  have hj : (rootRayLength A j : ℂ) ≠ 0 := by exact_mod_cast (rootRayLength_pos A h₀ j).ne'
  have H : (∑ k, star (V k i) * V k j) =
      (∑ k, star (V k i) * A j k)/(rootRayLength A j : ℂ) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    exact (mul_div_assoc _ _ _).symm
  rw [H,Hv]
  by_cases he : i=j
  · simp [he,hj]
  · simp [he]

end SingleCopyGisin.PairPencil
#print axioms SingleCopyGisin.PairPencil.orthogonal_normalized_root_frame
