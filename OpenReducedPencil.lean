module

public import OpenBraSeed
public import ConjugateTargetContinuation
public import RankNonDSomeInvertible

@[expose] public section

namespace SingleCopyGisin.PairPencil
open SingleCopyGisin.QubitOpening
open scoped Matrix

theorem reducedB_injective_of_det (K : Fin 2 → Fin 2 → Fin 2 → ℂ)
    (hK : (blochMat K).det ≠ 0) : Function.Injective (reducedB K) := by
  apply (hermitianInjective_reduce_iff K).mp
  intro X Y hX hY hXY
  let x := matrixToBloch X
  let y := matrixToBloch Y
  have h : reducedBloch K x = reducedBloch K y := by
    change matrixToBloch (reduceMatrix K (hermEntry (blochToHerm x))) =
      matrixToBloch (reduceMatrix K (hermEntry (blochToHerm y)))
    dsimp only [x,y]
    rw [hermEntry_of_matrixToBloch X hX,hermEntry_of_matrixToBloch Y hY]
    exact congrArg matrixToBloch hXY
  have h' : x = y := by
    have H := congrArg (inverseReducedBloch K) h
    simpa only [bloch_inverse_matrix_left K hK] using H
  have H := congrArg (fun z => (hermEntry (blochToHerm z) : Mat2)) h'
  dsimp only [x,y] at H
  simpa only [hermEntry_of_matrixToBloch X hX,hermEntry_of_matrixToBloch Y hY] using! H

theorem isOpen_injective_reducedB {E : Type*} [TopologicalSpace E]
    (K : E → Fin 2 → Fin 2 → Fin 2 → ℂ) (hK : Continuous K) :
    IsOpen {z | Function.Injective (reducedB (K z))} := by
  have hE : {z | Function.Injective (reducedB (K z))} = {z | (blochMat (K z)).det ≠ 0} :=
    Set.ext (fun z => ⟨blochMat_nonsingular _,reducedB_injective_of_det _⟩)
  rw [hE]
  exact isOpen_ne_fun (continuous_id.matrix_det.comp (continuous_blochMat.comp hK)) continuous_const

theorem minor2_contract_swap (K : Fin 2 → Fin 2 → Fin 2 → ℂ) (u : Fin 2 → ℂ) :
    minor2 (pencilContract (swapOutput K) u) = minor2 (pencilContract K u) := by
  simp only [minor2,pencilContract,swapOutput]
  ring

end SingleCopyGisin.PairPencil
#print axioms SingleCopyGisin.PairPencil.isOpen_injective_reducedB
