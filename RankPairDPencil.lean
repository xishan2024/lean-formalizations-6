module

public import RankPairRotate
public import RankActualThreePencil

@[expose] public section

open scoped BigOperators Matrix
namespace SingleCopyGisin
open Aligned PairPencil

def tripleFiber {n r : ℕ} (e : Fin (3+r) ≃ Fin n)
    (z : Fin 3 → Fin 2) (w : Fin r → Fin 2) : Fin n → Fin 2 :=
  fun j => Fin.append z w (e.symm j)

theorem tripleFiber_front {n r : ℕ} (e : Fin (3+r) ≃ Fin n)
    (z : Fin 3 → Fin 2) (w : Fin r → Fin 2) (i : Fin 3) :
    tripleFiber e z w (e (Fin.castAdd r i)) = z i := by
  simp [tripleFiber,Fin.append_left]

theorem tripleFiber_tail {n r : ℕ} (e : Fin (3+r) ≃ Fin n)
    (z : Fin 3 → Fin 2) (w : Fin r → Fin 2) (i : Fin r) :
    tripleFiber e z w (e (Fin.natAdd 3 i)) = w i := by
  simp [tripleFiber,Fin.append_right]

theorem tripleFiber_update {n r : ℕ} (e : Fin (3+r) ≃ Fin n)
    (z : Fin 3 → Fin 2) (w : Fin r → Fin 2) (i : Fin 3) (a : Fin 2) :
    Function.update (tripleFiber e z w) (e (Fin.castAdd r i)) a =
      tripleFiber e (Function.update z i a) w := by
  funext j
  obtain ⟨k,rfl⟩ := e.surjective j
  refine Fin.addCases (m := 3) (n := r) ?_ ?_ k
  · intro l
    rw [tripleFiber_front]
    by_cases h : l=i
    · subst l; simp
    · have hne : e (Fin.castAdd r l) ≠ e (Fin.castAdd r i) :=
        fun hh => h (Fin.castAdd_injective 3 r (e.injective hh))
      rw [Function.update_of_ne hne,tripleFiber_front,Function.update_of_ne h]
  · intro l
    have hne : e (Fin.natAdd 3 l) ≠ e (Fin.castAdd r i) := by
      intro hh
      have E := congrArg Fin.val (e.injective hh)
      simp at E
      omega
    rw [Function.update_of_ne hne,tripleFiber_tail,tripleFiber_tail]

theorem threeWord_update_source (k a b t : Fin 2) :
    Function.update (threeWord k a b) (2 : Fin 3) t = threeWord t a b := by
  funext j
  fin_cases j <;> rfl

theorem threeWord_update_trace (k a b t : Fin 2) :
    Function.update (threeWord k a b) (0 : Fin 3) t = threeWord k t b := by
  funext j
  fin_cases j <;> rfl

noncomputable def contractThreeTensor {n r : ℕ} (e : Fin (3+r) ≃ Fin n)
    (f : Tensor (Fin n)) (x : Fin r → Fin 2 → ℂ)
    (k a b : Fin 2) : ℂ :=
  ∑ w : Fin r → Fin 2, (∏ i, x i (w i)) * f (tripleFiber e (threeWord k a b) w)

theorem contractThreeTensor_act_source {n r : ℕ} (e : Fin (3+r) ≃ Fin n)
    (f : Tensor (Fin n)) (x : Fin r → Fin 2 → ℂ) (P : Mat2) :
    contractThreeTensor e (act (e (Fin.castAdd r (2 : Fin 3))) (fun i j => P j i) f) x =
      changePencil (contractThreeTensor e f x) P := by
  funext k a b
  unfold contractThreeTensor changePencil act
  simp_rw [tripleFiber_front,tripleFiber_update,threeWord_update_source,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro w _
  rw [show threeWord k a b 2 = k from rfl]
  ring

theorem contractThreeTensor_act_trace {n r : ℕ} (e : Fin (3+r) ≃ Fin n)
    (f : Tensor (Fin n)) (x : Fin r → Fin 2 → ℂ) (M : Mat2) :
    contractThreeTensor e (act (e (Fin.castAdd r (0 : Fin 3))) M f) x =
      rotateFirst (contractThreeTensor e f x) M := by
  funext k a b
  unfold contractThreeTensor rotateFirst act
  simp_rw [tripleFiber_front,tripleFiber_update,threeWord_update_trace,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro w _
  rw [show threeWord k a b 0 = a from rfl]
  ring

theorem pairD_physical_threePencil_not_injective {n r : ℕ}
    (e : Fin (3+r) ≃ Fin n) (ψ : PureState (fun _ : Fin n => 2))
    (x : Fin r → Fin 2 → ℂ)
    (h : PairD ψ (e (Fin.castAdd r (2 : Fin 3))) (e (Fin.castAdd r (0 : Fin 3)))) :
    ¬ Function.Injective (reducedB (actualThreePencil e ψ x)) := by
  let i := e (Fin.castAdd r (2 : Fin 3))
  let j := e (Fin.castAdd r (0 : Fin 3))
  have hij : i ≠ j := fun eq => (show (2 : Fin 3) ≠ 0 by decide)
    (Fin.castAdd_injective 3 r (e.injective eq))
  obtain ⟨U,V,hzero⟩ := h.rotated_pair_zero hij
  let K := contractThreeTensor e ψ.amp x
  let P : Mat2 := (Matrix.of (adj U.coef)).transpose
  let T : Mat2 := Matrix.of (adj V.coef)
  have rot : contractThreeTensor e (act j (adj V.coef) (act i (adj U.coef) ψ.amp)) x
      = rotateFirst (changePencil K P) T := by
    calc
      _ = rotateFirst (contractThreeTensor e (act i (adj U.coef) ψ.amp) x) T :=
        contractThreeTensor_act_trace e _ x T
      _ = _ := by rw [show contractThreeTensor e (act i (adj U.coef) ψ.amp) x = changePencil K P
        from contractThreeTensor_act_source e ψ.amp x P]
  have aligned : ∀ k a b : Fin 2, k ≠ a → rotateFirst (changePencil K P) T k a b = 0 := by
    intro k a b hka
    rw [← rot]
    apply Finset.sum_eq_zero
    intro w _
    have hne : tripleFiber e (threeWord k a b) w i ≠ tripleFiber e (threeWord k a b) w j := by
      simpa [i,j,tripleFiber_front,threeWord] using! hka
    rw [hzero _ hne,mul_zero]
  have fail := aligned_pair_not_injective _ aligned
  intro H
  apply fail
  apply (hermitianInjective_reduce_iff _).mp
  apply (hermitianInjective_rotateFirst _ T (basisAdj_unit V)).mpr
  apply (hermitianInjective_changePencil K P (basisAdj_transpose_minor_ne U)).mpr
  exact (hermitianInjective_reduce_iff K).mpr H

#print axioms pairD_physical_threePencil_not_injective
end SingleCopyGisin
