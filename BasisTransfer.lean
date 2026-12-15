module

public import TensorCompression
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

open scoped BigOperators Matrix
namespace SingleCopyGisin
section ChangeBasis

variable {k : ℕ}

theorem basis_cross_comp (V W : Basis k) (b a : Fin k) :
    (∑ z, star (∑ c, V.coef z c * W.coef c b) * V.coef z a) =
      star (W.coef a b) := by
  classical
  simp only [star_sum, star_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ c, star (W.coef c b) * (∑ z, star (V.coef z c) * V.coef z a) := by
      apply Finset.sum_congr rfl
      intro c _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      ring
    _ = _ := by
      simp_rw [V.inner, mul_ite, mul_one, mul_zero]
      simp

noncomputable def basisComp (V W : Basis k) : Basis k where
  coef := fun z b => ∑ c, V.coef z c * W.coef c b
  inner := by
    intro a b
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ = ∑ c, (∑ z, star (∑ d, V.coef z d * W.coef d a) * V.coef z c) * W.coef c b := by
        apply Finset.sum_congr rfl
        intro c _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro z _
        ring
      _ = _ := by
        simp_rw [basis_cross_comp]
        exact W.inner a b

theorem basis_row_inner (V : Basis k) (a b : Fin k) :
    (∑ z, V.coef a z * star (V.coef b z)) = if a = b then 1 else 0 := by
  classical
  let M : Matrix (Fin k) (Fin k) ℂ := V.coef
  have h : Mᴴ * M = 1 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.one_apply]
    simp only [Matrix.conjTranspose_apply]
    exact V.inner i j
  have hh : M * Mᴴ = 1 := mul_eq_one_comm.mp h
  have hrow := congrArg (fun N : Matrix (Fin k) (Fin k) ℂ => N a b) hh
  simp only [Matrix.mul_apply,Matrix.one_apply,Matrix.conjTranspose_apply] at hrow
  exact hrow

variable {n : ℕ} {d : Fin n → ℕ}

theorem witness_of_local_basis_change (V : (i : Fin n) → Basis (d i))
    (ψ φ : PureState d) (hψ : ψ.amp = liftTensor (fun i => (V i).coef) φ.amp)
    (hφ : HasFiniteNS2Witness φ) : HasFiniteNS2Witness ψ := by
  refine hasFiniteNS2Witness_of_lifted_menus (fun i => (V i).coef) hψ
    (fun _ => id) (fun _ => id) (fun _ _ => rfl) (fun i W => basisComp (V i) W) ?_ ?_ hφ
  · intro i W b a
    exact basis_cross_comp (V i) W b a
  · intro i W b hh
    exact False.elim (hh b rfl)

#print axioms witness_of_local_basis_change
#print axioms basis_row_inner
theorem liftTensor_pairing_adjoint
    (V : (i : Fin n) → Fin (d i) → Fin (d i) → ℂ) (f g : Word d → ℂ) :
    (∑ z, star (liftTensor V f z) * g z) =
      ∑ a, star (f a) * liftTensor (fun i a z => star (V i z a)) g a := by
  classical
  simp only [liftTensor,star_sum,star_mul,star_prod,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro z _
  ring

noncomputable def toLocalCoordinates (V : (i : Fin n) → Basis (d i)) (ψ : PureState d) :
    PureState d where
  amp := liftTensor (fun i a z => star ((V i).coef z a)) ψ.amp
  norm_one := by
    let W (i : Fin n) (a z : Fin (d i)) := star ((V i).coef z a)
    have hinv : liftTensor (fun i => (V i).coef) (liftTensor W ψ.amp) = ψ.amp := by
      funext z
      rw [liftTensor_comp]
      simp_rw [show ∀ i a b, (∑ t, (V i).coef a t * W i t b) =
        if a = b then 1 else 0 from fun i a b => basis_row_inner (V i) a b]
      exact liftTensor_id ψ.amp z
    have hn := liftTensor_pairing_adjoint W ψ.amp (liftTensor W ψ.amp)
    simp only [W,star_star] at hn
    change _ = ∑ a, star (ψ.amp a) *
      liftTensor (fun i => (V i).coef) (liftTensor W ψ.amp) a at hn
    rw [hinv] at hn
    have hsq (z : ℂ) : star z * z = ((‖z‖^2 : ℝ) : ℂ) := by
      rw [Complex.sq_norm,mul_comm,Complex.star_def,Complex.mul_conj]
    simp_rw [hsq,← Complex.ofReal_sum] at hn
    have hr := Complex.ofReal_injective hn
    exact hr.trans ψ.norm_one

theorem fromLocalCoordinates (V : (i : Fin n) → Basis (d i)) (ψ : PureState d) :
    ψ.amp = liftTensor (fun i => (V i).coef) (toLocalCoordinates V ψ).amp := by
  funext z
  symm
  change liftTensor (fun i => (V i).coef)
    (liftTensor (fun i a z => star ((V i).coef z a)) ψ.amp) z = _
  rw [liftTensor_comp]
  simp_rw [basis_row_inner]
  exact liftTensor_id ψ.amp z

theorem witness_of_local_coordinates (V : (i : Fin n) → Basis (d i)) (ψ : PureState d)
    (h : HasFiniteNS2Witness (toLocalCoordinates V ψ)) : HasFiniteNS2Witness ψ :=
  witness_of_local_basis_change V _ _ (fromLocalCoordinates V ψ) h

#print axioms witness_of_local_coordinates
end ChangeBasis
end SingleCopyGisin
