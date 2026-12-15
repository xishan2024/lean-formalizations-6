module

public import AffineBlochGood

@[expose] public section

namespace SingleCopyGisin.PairPencil
open scoped Matrix BigOperators
open SingleCopyGisin.QubitOpening

noncomputable def affineProjector (z : ℂ) : Mat2 :=
  fun a b => affineSourceRay z a * star (affineSourceRay z b)

theorem affineProjector_chart (z : ℂ) :
    matrixToBloch (affineProjector z) =
      ((1 + Complex.normSq z)/2) • sourceChartOfAffine z := by
  have hden : 1 + z.re^2 + z.im^2 ≠ 0 := by positivity
  have h00 : (affineProjector z 0 0).re = 1 := by simp [affineProjector,affineSourceRay]
  have h11 : (affineProjector z 1 1).re = Complex.normSq z := by
    have he := Complex.mul_conj z
    simpa [affineProjector,affineSourceRay] using congrArg Complex.re he
  have hden' : 1 + z.re*z.re + z.im*z.im ≠ 0 := by simpa [pow_two] using hden
  apply Prod.ext
  · change ((affineProjector z 0 0).re + (affineProjector z 1 1).re)/2 = ((1+Complex.normSq z)/2)*1
    rw [mul_one,h00,h11]
  · funext j
    fin_cases j
    · change (1 * star z).re =
        ((1+Complex.normSq z)/2)*(2*z.re/(1+z.re^2+(-z.im)^2))
      simp only [one_mul,Complex.star_def,Complex.conj_re,Complex.conj_im,Complex.normSq_apply,neg_sq]
      field_simp [hden,hden']
      ring
    · change (1 * star z).im =
        ((1+Complex.normSq z)/2)*(2*(-z.im)/(1+z.re^2+(-z.im)^2))
      simp only [one_mul,Complex.star_def,Complex.conj_re,Complex.conj_im,Complex.normSq_apply,neg_sq]
      field_simp [hden,hden']
      ring
    · change ((affineProjector z 0 0).re - (affineProjector z 1 1).re)/2 =
        ((1+Complex.normSq z)/2)*((1-z.re^2-(-z.im)^2)/(1+z.re^2+(-z.im)^2))
      rw [h00,h11,Complex.normSq_apply,neg_sq]
      field_simp [hden,hden']
      ring

#print axioms affineProjector_chart
end SingleCopyGisin.PairPencil
