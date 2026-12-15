module

public import SourceCoordinatesWake
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section

namespace SingleCopyGisin.PairPencil
open scoped BigOperators Matrix

theorem reduced_double_injective (u v : ℂ) (hu : u ≠ 0) :
    Function.Injective (reducedB (doubleColumns u v)) := by
  intro A B h
  apply (doubleRootMap_bijective u v hu).injective
  apply hermEntry_injective
  funext i j
  rw [← reducedB_double_eq,← reducedB_double_eq,h]

theorem double_swap (u v : ℂ) :
    swapOutput (doubleColumns u v) = doubleColumns v u := by
  funext i a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;> rfl

/-- On an actual double-product-root pencil, normalize the first root and
subtract the companion's vacuum coefficient by a change of source basis.
The two physical trace maps are both injective. -/
theorem double_root_physical_injective
    (K : Fin 2 → Fin 2 → Fin 2 → ℂ) (α : ℂ) (hα : α ≠ 0)
    (hK : ∀ a b, K 0 a b = if a = 0 ∧ b = 0 then α else 0)
    (h11 : K 1 1 1 = 0) (h01 : K 1 0 1 ≠ 0) (h10 : K 1 1 0 ≠ 0) :
    Function.Injective (reducedB K) ∧ Function.Injective (reducedB (swapOutput K)) := by
  let P : Mat2 := !![α⁻¹,-K 1 0 0 / α; 0,1]
  have hP : minor2 P ≠ 0 := by
    simp [P,minor2,hα]
  have H : changePencil K P = doubleColumns (K 1 0 1) (K 1 1 0) := by
    funext i a b
    fin_cases i <;> fin_cases a <;> fin_cases b <;>
      norm_num [changePencil,P,Fin.sum_univ_two,hK,h11,doubleColumns] <;>
      field_simp [hα] <;> ring
  constructor
  · rw [← hermitianInjective_reduce_iff,← hermitianInjective_changePencil K P hP,
        hermitianInjective_reduce_iff,H]
    exact reduced_double_injective _ _ h01
  · rw [← hermitianInjective_reduce_iff,← hermitianInjective_changePencil (swapOutput K) P hP,
        hermitianInjective_reduce_iff,swapOutput_changePencil,H,double_swap]
    exact reduced_double_injective _ _ h10

end SingleCopyGisin.PairPencil
#print axioms SingleCopyGisin.PairPencil.double_root_physical_injective
