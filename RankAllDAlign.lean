module

public import Faithful

@[expose] public section

open scoped BigOperators
namespace SingleCopyGisin
open Aligned

def PairD {n : ℕ} (ψ : PureState (fun _ : Fin n => 2)) (i j : Fin n) : Prop :=
  ∃ V : (k : Fin n) → Basis 2, ∀ z : Fin n → Fin 2,
    z i ≠ z j → (toLocalCoordinates V ψ).amp z = 0

theorem PairD.agreement {n : ℕ} {ψ : PureState (fun _ : Fin n => 2)}
    {i j : Fin n} (h : PairD ψ i j) :
    ∃ U W : Basis 2, act i (signInBasis U) ψ.amp = act j (signInBasis W) ψ.amp := by
  obtain ⟨V, hV⟩ := h
  refine ⟨V i, V j, original_sign_agrees V ψ i j ?_⟩
  apply Finset.sum_eq_zero
  intro z _
  by_cases e : z i ≠ z j
  · simp [e, hV z e]
  · simp [e]

noncomputable def swappedQubitBasis (V : Basis 2) : Basis 2 where
  coef := fun z b => V.coef z (Equiv.swap 0 1 b)
  inner := by
    intro a b
    simpa only [(Equiv.swap (0 : Fin 2) 1).injective.eq_iff] using
      V.inner (Equiv.swap 0 1 a) (Equiv.swap 0 1 b)

theorem signInBasis_swap (V : Basis 2) :
    signInBasis (swappedQubitBasis V) = fun a b => -signInBasis V a b := by
  funext a b
  norm_num [signInBasis, mul, adj, diagonal, sign, swappedQubitBasis, Fin.sum_univ_two,
    Equiv.swap_apply_left, Equiv.swap_apply_right]

noncomputable def basisAdjQubit (V : Basis 2) : Basis 2 where
  coef := adj V.coef
  inner := by
    intro a b
    simpa [adj,star_star] using basis_row_inner V a b

theorem adj_mul_qubit (U V : Mat) : adj (mul U V) = mul (adj V) (adj U) := by
  funext a b
  simp only [adj,mul,star_sum,star_mul]

theorem signInBasis_conjugate (U V : Basis 2) :
    signInBasis (basisComp (basisAdjQubit U) V) =
      mul (mul (adj U.coef) (signInBasis V)) U.coef := by
  change mul (mul (mul (adj U.coef) V.coef) diagonal) (adj (mul (adj U.coef) V.coef)) = _
  rw [adj_mul_qubit]
  have hh : adj (adj U.coef) = U.coef := by funext a b; simp [adj]
  rw [hh]
  simp only [signInBasis, mul_assoc_matrix]

theorem signInBasis_self (U : Basis 2) :
    signInBasis (basisComp (basisAdjQubit U) U) = diagonal := by
  change mul (mul (mul (adj U.coef) U.coef) diagonal)
      (adj (mul (adj U.coef) U.coef)) = diagonal
  rw [basis_left_matrix,one_mul_matrix]
  have hh : adj (fun a b : Fin 2 => if a=b then (1:ℂ) else 0) =
      (fun a b => if a=b then 1 else 0) := by
    funext a b
    by_cases h : a=b
    · subst b; simp [adj]
    · simp [adj,h,Ne.symm h]
  rw [hh,mul_one_matrix]

theorem conjugate_action_of_coordinates {n : ℕ} (F : (i : Fin n) → Basis 2)
    (ψ : PureState (fun _ : Fin n => 2)) (i : Fin n) (W : Basis 2) :
    act i (signInBasis (basisComp (basisAdjQubit (F i)) W))
      (toLocalCoordinates F ψ).amp =
    liftTensor (fun k => adj (F k).coef) (act i (signInBasis W) ψ.amp) := by
  change act i _ (liftTensor (fun k => adj (F k).coef) ψ.amp) = _
  apply act_liftTensor_intertwine
  rw [signInBasis_conjugate,mul_assoc_matrix _ (F i).coef,basis_right_matrix,mul_one_matrix]

theorem allD_aligned_ghz {n : ℕ} (hn : 2 ≤ n)
    (ψ : PureState (fun _ : Fin n => 2)) (hψ : Genuine ψ) (a : Fin n)
    (hd : ∀ j, j ≠ a → PairD ψ a j) :
    ∃ V : (i : Fin n) → Basis 2, ∀ z : Fin n → Fin 2,
      (toLocalCoordinates V ψ).amp z =
      (if z = (fun _ => 0) then (toLocalCoordinates V ψ).amp (fun _ => 0) else 0) +
      (if z = (fun _ => 1) then (toLocalCoordinates V ψ).amp (fun _ => 1) else 0) := by
  classical
  have hb : ∃ b : Fin n, b ≠ a := by
    let zero : Fin n := ⟨0, by omega⟩
    let one : Fin n := ⟨1, by omega⟩
    have hh : zero ≠ one := by
      intro e
      have hv := congrArg Fin.val e
      norm_num [zero, one] at hv
    by_cases h : zero = a
    · exact ⟨one, by intro e; exact hh (h.trans e.symm)⟩
    · exact ⟨zero,h⟩
  obtain ⟨b,hba⟩ := hb
  obtain ⟨U,W,href⟩ := (hd b hba).agreement
  have per (j : Fin n) (hja : j ≠ a) :
      ∃ T : Basis 2, act a (signInBasis U) ψ.amp = act j (signInBasis T) ψ.amp := by
    by_cases hjb : j=b
    · subst j; exact ⟨W,href⟩
    obtain ⟨L,R,hpair⟩ := (hd j hja).agreement
    have hcomm : mul (signInBasis U) (signInBasis L) = mul (signInBasis L) (signInBasis U) :=
      faithful_center_of_genuine ψ hψ hn a
        (commutator_kills_of_agreement hba.symm hja.symm (Ne.symm hjb) _ _ _ _ _ href hpair)
    let S := signInBasis (basisComp (basisAdjQubit U) L)
    have he : mul diagonal S = mul S diagonal := by
      have conjugate := congrArg (fun M => mul (mul (adj U.coef) M) U.coef) hcomm
      have adjU : mul (adj U.coef) U.coef = fun x y => if x=y then 1 else 0 :=
        basis_left_matrix U
      have coU : mul U.coef (adj U.coef) = fun x y => if x=y then 1 else 0 :=
        basis_right_matrix U
      have cm (A B : Mat) :
          mul (mul (mul (adj U.coef) A) U.coef)
              (mul (mul (adj U.coef) B) U.coef) =
            mul (mul (adj U.coef) (mul A B)) U.coef := by
        simp only [mul_assoc_matrix]
        rw [← mul_assoc_matrix U.coef,coU,one_mul_matrix]
      change mul diagonal (signInBasis (basisComp (basisAdjQubit U) L)) =
        mul (signInBasis (basisComp (basisAdjQubit U) L)) diagonal
      rw [← signInBasis_self U, signInBasis_conjugate U U,signInBasis_conjugate U L,cm,cm]
      exact conjugate
    have back_cancel (M : Mat) :
        mul U.coef (mul (mul (mul (adj U.coef) M) U.coef) (adj U.coef)) = M := by
      rw [mul_assoc_matrix (mul (adj U.coef) M), basis_right_matrix, mul_one_matrix,
        ← mul_assoc_matrix U.coef, basis_right_matrix, one_mul_matrix]
    have hsq : mul S S 0 0 = 1 := by
      dsimp only [S]
      rw [signInBasis_square]
      rfl
    rcases commuting_involution_eq_signed S he (signInBasis_trace _) hsq with hs | hs
    · have hh : signInBasis L = signInBasis U := by
        change signInBasis (basisComp (basisAdjQubit U) L) = diagonal at hs
        rw [← signInBasis_self U,signInBasis_conjugate,signInBasis_conjugate] at hs
        have back := congrArg (fun M => mul U.coef (mul M (adj U.coef))) hs
        simpa only [back_cancel] using back
      exact ⟨R, by simpa only [hh] using hpair⟩
    · have hh : signInBasis L = signInBasis (swappedQubitBasis U) := by
        change signInBasis (basisComp (basisAdjQubit U) L) = _ at hs
        rw [← signInBasis_self U, ← signInBasis_swap] at hs
        -- In this line use conjugation of the swapped U, proved entrywise below.
        have ht : signInBasis (basisComp (basisAdjQubit U) (swappedQubitBasis U)) =
            signInBasis (swappedQubitBasis (basisComp (basisAdjQubit U) U)) := rfl
        rw [← ht, signInBasis_conjugate,signInBasis_conjugate] at hs
        have back := congrArg (fun M => mul U.coef (mul M (adj U.coef))) hs
        simpa only [back_cancel] using back
      refine ⟨swappedQubitBasis R,?_⟩
      rw [hh,signInBasis_swap,act_neg] at hpair
      rw [signInBasis_swap,act_neg]
      funext z
      simpa using congrArg Neg.neg (congrFun hpair z)
  let V (j : Fin n) : Basis 2 := if h : j = a then U else Classical.choose (per j h)
  have hv : ∀ j, act a (signInBasis (V a)) ψ.amp = act j (signInBasis (V j)) ψ.amp := by
    intro j
    by_cases h : j=a
    · subst j; rfl
    · simpa [V,h] using Classical.choose_spec (per j h)
  refine ⟨V, aligned_ghz_amplitudes a _ ?_⟩
  intro j
  have hA := conjugate_action_of_coordinates V ψ a (V a)
  have hJ := conjugate_action_of_coordinates V ψ j (V j)
  rw [signInBasis_self] at hA hJ
  rw [hA,hJ,hv j]

#print axioms allD_aligned_ghz
end SingleCopyGisin

