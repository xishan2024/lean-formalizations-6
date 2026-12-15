module

public import ActualDoubleRoot

@[expose] public section

namespace SingleCopyGisin.PairPencil
open Matrix
open scoped BigOperators Matrix

noncomputable def pivotScale (t : ℂ) : ℂ := (Real.sqrt (1+Complex.normSq t) : ℝ)

noncomputable def pivotUnitary (t : ℂ) : Mat2 :=
  fun i j => (if i=0 then if j=0 then 1 else t
    else if j=0 then -star t else 1) / pivotScale t

theorem pivotScale_ne (t : ℂ) : pivotScale t ≠ 0 := by
  have H : 0 < Real.sqrt (1+Complex.normSq t) :=
    Real.sqrt_pos.mpr (by linarith [Complex.normSq_nonneg t])
  unfold pivotScale
  exact_mod_cast H.ne'

theorem pivotScale_sq (t : ℂ) :
   (pivotScale t)^2 = 1+t*star t := by
  rw [Complex.star_def,Complex.mul_conj]
  unfold pivotScale
  exact_mod_cast Real.sq_sqrt (by linarith [Complex.normSq_nonneg t] : 0 ≤ 1+Complex.normSq t)

theorem pivotUnitary_unitary (t : ℂ) : (pivotUnitary t)ᴴ * pivotUnitary t = 1 := by
  ext i j
  have hz := pivotScale_ne t
  have hh := pivotScale_sq t
  have hstar : star (pivotScale t) = pivotScale t := by
    simp [pivotScale,Complex.star_def]
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two,pivotUnitary,
      Matrix.one_apply,Fin.zero_eta,Fin.mk_one,zero_ne_one,one_ne_zero,
      ite_true,ite_false,if_pos,if_neg,star_div₀,hstar,star_one,star_neg,star_star] <;>
    field_simp [hz]
  all_goals ring_nf at hh ⊢
  all_goals first | exact hh.symm | rfl

theorem pivot_unitary_dot (t : ℂ) (x : Fin 2 → ℂ) :
    (∑ i, pivotUnitary t 0 i*x i) = (x 0+t*x 1)/pivotScale t := by
  simp [pivotUnitary,Fin.sum_univ_two]
  ring

theorem common_unitary_pivot (R S : Mat2)
    (hr : minor2 R = 0) (hs : minor2 S = 0) (hrn : R ≠ 0) (hsn : S ≠ 0) :
    ∃ U V : Mat2, Uᴴ*U=1 ∧ Vᴴ*V=1 ∧
      (∑ a, ∑ b, U 0 a * V 0 b * R a b) ≠ 0 ∧
      (∑ a, ∑ b, U 0 a * V 0 b * S a b) ≠ 0 := by
  obtain ⟨x,y,hx,hy,hR⟩ := nonzero_rank_one_factors R hr hrn
  obtain ⟨w,z,hw,hz,hS⟩ := nonzero_rank_one_factors S hs hsn
  have H (u : Fin 2 → ℂ) (h : u ≠ 0) : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
    by_contra! hh
    apply h
    funext j
    fin_cases j
    · exact hh.1
    · exact hh.2
  obtain ⟨t,ht,ht'⟩ := two_factors_common_affine_chart _ _ _ _ (H x hx) (H w hw)
  obtain ⟨s,hs,hs'⟩ := two_factors_common_affine_chart _ _ _ _ (H y hy) (H z hz)
  refine ⟨pivotUnitary t,pivotUnitary s,pivotUnitary_unitary t,pivotUnitary_unitary s,?_,?_⟩
  all_goals
    have HH (a b : Fin 2 → ℂ) (ha : a 0+t*a 1 ≠ 0) (hb : b 0+s*b 1 ≠ 0) :
        (∑ i, ∑ j, pivotUnitary t 0 i * pivotUnitary s 0 j * (a i*b j)) ≠ 0 := by
      have E : (∑ i, ∑ j, pivotUnitary t 0 i * pivotUnitary s 0 j * (a i*b j)) =
          (∑ i, pivotUnitary t 0 i*a i)*(∑ j,pivotUnitary s 0 j*b j) := by
        simp only [Fin.sum_univ_two]
        ring
      rw [E,pivot_unitary_dot,pivot_unitary_dot]
      exact mul_ne_zero (div_ne_zero ha (pivotScale_ne t)) (div_ne_zero hb (pivotScale_ne s))
  · simpa only [hR] using HH x y ht hs
  · simpa only [hS] using HH w z ht' hs'

end SingleCopyGisin.PairPencil
#print axioms SingleCopyGisin.PairPencil.common_unitary_pivot
