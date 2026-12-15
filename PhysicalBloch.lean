module

public import LocalBlochOpenness
public import RankOneBloch
public import PencilOutputBasis

@[expose] public section

namespace SingleCopyGisin.PairPencil
open scoped BigOperators Matrix
open SingleCopyGisin.QubitOpening

noncomputable def blochToHerm (z : RealBloch) : Herm2 :=
  (z.1 + z.2 2,z.1 - z.2 2,(z.2 0 : ℂ) + (z.2 1 : ℂ) * Complex.I)

noncomputable def hermToBloch (z : Herm2) : RealBloch :=
  ((z.1+z.2.1)/2, ![z.2.2.re,z.2.2.im,(z.1-z.2.1)/2])

theorem hermToBloch_blochToHerm (z : RealBloch) : hermToBloch (blochToHerm z) = z := by
  apply Prod.ext
  · simp [hermToBloch,blochToHerm]
  · funext j
    fin_cases j <;> simp [hermToBloch,blochToHerm,Complex.mul_re,Complex.mul_im,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one] <;> ring

theorem blochToHerm_hermToBloch (z : Herm2) : blochToHerm (hermToBloch z) = z := by
  apply Prod.ext
  · simp [hermToBloch,blochToHerm,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
    ring
  · apply Prod.ext
    · simp [hermToBloch,blochToHerm,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
      ring
    · apply Complex.ext <;> simp [hermToBloch,blochToHerm,Complex.mul_re,Complex.mul_im,
        Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]

theorem bloch_rank_one_det (z : RealBloch) :
    (blochToHerm z).1*(blochToHerm z).2.1 = Complex.normSq (blochToHerm z).2.2
      ↔ traceLightCone z := by
  simp [blochToHerm,traceLightCone,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
    Fin.sum_univ_succ]
  constructor <;> intro H <;> nlinarith

theorem physical_source_of_bloch (z : RealBloch) (h : traceLightCone z) (hp : 0 < z.1) :
    ∃ u : Fin 2 → ℂ, ∀ i j, hermEntry (blochToHerm z) i j = u i * star (u j) := by
  apply positive_rank_one_factor
  · exact (bloch_rank_one_det z).mpr h
  · simp [blochToHerm]
    linarith

theorem reduced_matrix_hermitian (K : Fin 2 → Fin 2 → Fin 2 → ℂ)
    (X : Mat2) (h : Xᴴ = X) : (reduceMatrix K X)ᴴ = reduceMatrix K X := by
  have hX (a b : Fin 2) : star (X a b) = X b a :=
    congrFun (congrFun h b) a
  ext i j
  change star (reduceMatrix K X j i) = reduceMatrix K X i j
  unfold reduceMatrix
  simp only [star_sum,star_mul,star_star,hX]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

end SingleCopyGisin.PairPencil
#print axioms SingleCopyGisin.PairPencil.physical_source_of_bloch
#print axioms SingleCopyGisin.PairPencil.reduced_matrix_hermitian
