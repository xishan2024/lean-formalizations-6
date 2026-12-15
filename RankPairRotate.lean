module

public import RankAllDAlign
public import PencilOutputBasis

@[expose] public section

open scoped BigOperators Matrix
namespace SingleCopyGisin
open Aligned PairPencil

theorem diag_mul_adj_qubit (V : Basis 2) :
    Aligned.mul diagonal (adj V.coef) = Aligned.mul (adj V.coef) (signInBasis V) := by
  conv_rhs => rw [signInBasis, ← mul_assoc_matrix, ← mul_assoc_matrix, basis_left_matrix,
    one_mul_matrix]

theorem pair_rotation_eq_on_tensor {n : ℕ} (f : Tensor (Fin n)) {i j : Fin n}
    (hij : i ≠ j) (U V : Basis 2)
    (h : act i (signInBasis U) f = act j (signInBasis V) f) :
    act i diagonal (act j (adj V.coef) (act i (adj U.coef) f)) =
      act j diagonal (act j (adj V.coef) (act i (adj U.coef) f)) := by
  calc
    _ = act j (adj V.coef) (act i diagonal (act i (adj U.coef) f)) :=
      act_commute hij _ _ _
    _ = act j (adj V.coef) (act i (adj U.coef) (act i (signInBasis U) f)) := by
      rw [act_mul,diag_mul_adj_qubit,← act_mul]
    _ = act j (adj V.coef) (act i (adj U.coef) (act j (signInBasis V) f)) := by rw [h]
    _ = act j (adj V.coef) (act j (signInBasis V) (act i (adj U.coef) f)) := by
      rw [act_commute hij (adj U.coef) (signInBasis V)]
    _ = _ := by rw [act_mul,act_mul,diag_mul_adj_qubit]

theorem PairD.rotated_pair_zero {n : ℕ} {ψ : PureState (fun _ : Fin n => 2)}
    {i j : Fin n} (hij : i ≠ j) (h : PairD ψ i j) :
    ∃ U V : Basis 2, ∀ z : Fin n → Fin 2, z i ≠ z j →
      act j (adj V.coef) (act i (adj U.coef) ψ.amp) z = 0 := by
  obtain ⟨U,V,hUV⟩ := h.agreement
  refine ⟨U,V,?_⟩
  intro z hz
  by_contra hne
  let f := act j (adj V.coef) (act i (adj U.coef) ψ.amp)
  have hh := congrFun (pair_rotation_eq_on_tensor ψ.amp hij U V hUV) z
  rw [act_diagonal,act_diagonal] at hh
  have he := mul_right_cancel₀ hne hh
  have hinj : Function.Injective sign := by
    intro u v hv
    fin_cases u <;> fin_cases v <;> first | rfl | norm_num [sign] at hv
  exact hz (hinj he)

theorem basisAdj_unit (V : Basis 2) : (Matrix.of (adj V.coef))ᴴ * (Matrix.of (adj V.coef)) = 1 := by
  have h : (Matrix.of (adj V.coef))ᴴ = Matrix.of V.coef := by
    ext i j
    simp [adj,Matrix.conjTranspose_apply]
  rw [h]
  ext i j
  exact congrFun (congrFun (basis_right_matrix V) i) j

theorem basisAdj_transpose_minor_ne (V : Basis 2) : minor2 (Matrix.of (adj V.coef)).transpose ≠ 0 := by
  unfold minor2
  rw [← Matrix.det_fin_two,Matrix.det_transpose]
  intro hz
  have h := congrArg Matrix.det (basisAdj_unit V)
  rw [Matrix.det_mul,Matrix.det_one,hz,mul_zero] at h
  exact zero_ne_one h

#print axioms PairD.rotated_pair_zero
end SingleCopyGisin
