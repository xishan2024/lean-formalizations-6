module

public import DoubleRootPhysical

@[expose] public section

namespace SingleCopyGisin.PairPencil
open scoped BigOperators Matrix

noncomputable def rotateFirst (K : Fin 2 → Fin 2 → Fin 2 → ℂ) (U : Mat2)
    (i a b : Fin 2) : ℂ := ∑ t, U a t * K i t b

noncomputable def rotateSecond (K : Fin 2 → Fin 2 → Fin 2 → ℂ) (U : Mat2)
    (i a b : Fin 2) : ℂ := ∑ t, U b t * K i a t

theorem reduce_rotateFirst (K : Fin 2 → Fin 2 → Fin 2 → ℂ)
    (U X : Mat2) (hU : Uᴴ * U = 1) :
    reduceMatrix (rotateFirst K U) X = reduceMatrix K X := by
  have H (s t : Fin 2) :
      (∑ a, U a s * star (U a t)) = if s = t then 1 else (0:ℂ) := by
    have P := congrFun (congrFun hU t) s
    simpa [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,
      mul_comm,eq_comm] using P
  ext b b'
  calc
    _ = ∑ s, ∑ t, (∑ a, U a s * star (U a t)) *
      ∑ i, ∑ j, K i s b * X i j * star (K j t b') := by
      simp only [reduceMatrix,rotateFirst,Fin.sum_univ_two,star_add,star_mul]
      ring
    _ = _ := by
      simp_rw [H,ite_mul,one_mul,zero_mul]
      simp [reduceMatrix,Finset.sum_ite_eq']

theorem reduce_rotateSecond (K : Fin 2 → Fin 2 → Fin 2 → ℂ) (U X : Mat2) :
    reduceMatrix (rotateSecond K U) X = U * reduceMatrix K X * Uᴴ := by
  ext b b'
  simp only [reduceMatrix,rotateSecond,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Fin.sum_univ_two,star_add,star_mul]
  ring

theorem hermitianInjective_rotateFirst (K : Fin 2 → Fin 2 → Fin 2 → ℂ)
    (U : Mat2) (hU : Uᴴ*U = 1) :
    HermitianInjective (reduceMatrix (rotateFirst K U)) ↔
      HermitianInjective (reduceMatrix K) := by
  have H : reduceMatrix (rotateFirst K U) = reduceMatrix K :=
    funext fun X => reduce_rotateFirst K U X hU
  rw [H]

theorem hermitianInjective_rotateSecond (K : Fin 2 → Fin 2 → Fin 2 → ℂ)
    (U : Mat2) (hU : Uᴴ*U = 1) :
    HermitianInjective (reduceMatrix (rotateSecond K U)) ↔
      HermitianInjective (reduceMatrix K) := by
  constructor
  · intro h X Y hx hy hxy
    apply h X Y hx hy
    simp only [reduce_rotateSecond,hxy]
  · intro h X Y hx hy hxy
    apply h X Y hx hy
    apply congruence_injective_of_left_inverse U Uᴴ hU
    simpa only [reduce_rotateSecond] using hxy

theorem swap_rotateFirst (K : Fin 2 → Fin 2 → Fin 2 → ℂ) (U : Mat2) :
    swapOutput (rotateFirst K U) = rotateSecond (swapOutput K) U := rfl

theorem swap_rotateSecond (K : Fin 2 → Fin 2 → Fin 2 → ℂ) (U : Mat2) :
    swapOutput (rotateSecond K U) = rotateFirst (swapOutput K) U := rfl

theorem both_pencil_traces_injective_change_output
    (K : Fin 2 → Fin 2 → Fin 2 → ℂ) (U V : Mat2) (hU : Uᴴ*U = 1) (hV : Vᴴ*V = 1) :
    (Function.Injective (reducedB (rotateFirst (rotateSecond K V) U)) ∧
      Function.Injective (reducedB (swapOutput (rotateFirst (rotateSecond K V) U)))) ↔
    (Function.Injective (reducedB K) ∧ Function.Injective (reducedB (swapOutput K))) := by
  simp only [swap_rotateFirst,swap_rotateSecond, ← hermitianInjective_reduce_iff,
    hermitianInjective_rotateFirst _ U hU,hermitianInjective_rotateFirst _ V hV,
    hermitianInjective_rotateSecond _ U hU,hermitianInjective_rotateSecond _ V hV]

end SingleCopyGisin.PairPencil
#print axioms SingleCopyGisin.PairPencil.both_pencil_traces_injective_change_output
