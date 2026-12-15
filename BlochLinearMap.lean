module

public import PhysicalBloch
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

namespace SingleCopyGisin.PairPencil
open scoped BigOperators Matrix
open SingleCopyGisin.QubitOpening

theorem hermEntry_bloch_add (z w : RealBloch) :
    (hermEntry (blochToHerm (z+w)) : Mat2) =
      hermEntry (blochToHerm z) + hermEntry (blochToHerm w) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hermEntry,blochToHerm,Complex.ofReal_add,star_add,star_mul,add_mul] <;> ring

theorem hermEntry_bloch_smul (r : ℝ) (z : RealBloch) :
    (hermEntry (blochToHerm (r • z)) : Mat2) =
      (r : ℂ) • (hermEntry (blochToHerm z) : Mat2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hermEntry,blochToHerm,smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_add,
      Complex.ofReal_sub,star_add,star_mul,mul_add] <;> ring

theorem reduceMatrix_add (K : Fin 2 → Fin 2 → Fin 2 → ℂ) (X Y : Mat2) :
    reduceMatrix K (X+Y) = reduceMatrix K X + reduceMatrix K Y := by
  ext i j
  simp [reduceMatrix,Finset.sum_add_distrib,mul_add,add_mul]

theorem reduceMatrix_smul (K : Fin 2 → Fin 2 → Fin 2 → ℂ) (r : ℂ) (X : Mat2) :
    reduceMatrix K (r • X) = r • reduceMatrix K X := by
  ext i j
  simp only [reduceMatrix,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  ring

noncomputable def matrixToBloch (X : Mat2) : RealBloch :=
  hermToBloch ((X 0 0).re,(X 1 1).re,X 0 1)

theorem matrixToBloch_add (X Y : Mat2) :
    matrixToBloch (X+Y) = matrixToBloch X + matrixToBloch Y := by
  apply Prod.ext
  · simp [matrixToBloch,hermToBloch]
    ring
  · funext j
    fin_cases j <;> simp [matrixToBloch,hermToBloch,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_fin_one] <;> ring

theorem matrixToBloch_realMul (r : ℝ) (X : Mat2) :
    matrixToBloch ((r : ℂ) • X) = r • matrixToBloch X := by
  apply Prod.ext
  · simp [matrixToBloch,hermToBloch,Complex.mul_re,smul_eq_mul]
    ring
  · funext j
    fin_cases j <;> simp [matrixToBloch,hermToBloch,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_fin_one,Complex.mul_re,Complex.mul_im,smul_eq_mul] <;> ring

theorem hermEntry_of_matrixToBloch (X : Mat2) (h : Xᴴ = X) :
    (hermEntry (blochToHerm (matrixToBloch X)) : Mat2) = X := by
  unfold matrixToBloch
  rw [blochToHerm_hermToBloch]
  exact hermEntry_recovers X h

noncomputable def reducedBloch (K : Fin 2 → Fin 2 → Fin 2 → ℂ) : RealBloch →ₗ[ℝ] RealBloch where
  toFun z := matrixToBloch (reduceMatrix K (hermEntry (blochToHerm z)))
  map_add' z w := by erw [hermEntry_bloch_add,reduceMatrix_add,matrixToBloch_add]
  map_smul' r z := by erw [hermEntry_bloch_smul,reduceMatrix_smul,matrixToBloch_realMul,RingHom.id_apply]

theorem reducedBloch_injective (K : Fin 2 → Fin 2 → Fin 2 → ℂ)
    (h : Function.Injective (reducedB K)) : Function.Injective (reducedBloch K) := by
  intro x y hxy
  have H : (reduceMatrix K (hermEntry (blochToHerm x))) =
      (reduceMatrix K (hermEntry (blochToHerm y))) := by
    change matrixToBloch _ = matrixToBloch _ at hxy
    have hh := congrArg (fun z : RealBloch => (hermEntry (blochToHerm z) : Mat2)) hxy
    rwa [hermEntry_of_matrixToBloch _ (reduced_matrix_hermitian K _ (hermEntry_isHermitian _)),
      hermEntry_of_matrixToBloch _ (reduced_matrix_hermitian K _ (hermEntry_isHermitian _))] at hh
  have G := (hermitianInjective_reduce_iff K).mpr h _ _ (hermEntry_isHermitian _) (hermEntry_isHermitian _) H
  have E := congrArg hermToBloch (hermEntry_injective G)
  simpa only [hermToBloch_blochToHerm] using E

noncomputable def reducedBlochEquiv (K : Fin 2 → Fin 2 → Fin 2 → ℂ)
    (h : Function.Injective (reducedB K)) : RealBloch ≃L[ℝ] RealBloch :=
  (LinearEquiv.ofBijective (reducedBloch K) ⟨reducedBloch_injective K h,
    LinearMap.surjective_of_injective (reducedBloch_injective K h)⟩).toContinuousLinearEquiv

end SingleCopyGisin.PairPencil
#print axioms SingleCopyGisin.PairPencil.reducedBlochEquiv
