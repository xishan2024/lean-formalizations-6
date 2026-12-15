module

public import RankPairDFixedRoots
public import PencilLeading

@[expose] public section

open scoped BigOperators Matrix

namespace SingleCopyGisin
open PairPencil

theorem actualThreePencil_differentiable {n r : ℕ} (e : Fin (3+r) ≃ Fin n)
    (ψ : PureState (fun _ : Fin n => 2)) (k a b : Fin 2) :
    Differentiable ℂ (fun x => actualThreePencil e ψ x k a b) := by
  unfold actualThreePencil
  apply Differentiable.fun_sum
  intro w _
  apply Differentiable.fun_mul _ (differentiable_const _)
  let g (i : Fin r) (x : Fin r → Fin 2 → ℂ) : ℂ := x i (w i)
  have dg (i : Fin r) : Differentiable ℂ (g i) := by
    have D : Differentiable ℂ (fun x : Fin r → Fin 2 → ℂ => x i) := differentiable_apply i
    exact (differentiable_apply (w i)).comp D
  change Differentiable ℂ (fun x => ∏ i ∈ Finset.univ, g i x)
  generalize (Finset.univ : Finset (Fin r)) = S
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using (differentiable_const (1:ℂ))
  | insert i s hn ih =>
    simp only [Finset.prod_insert hn]
    exact (dg i).mul ih

theorem pairD_of_invertible_root_frame_patch {n r : ℕ}
    (e : Fin (3+r) ≃ Fin n) (ψ : PureState (fun _ : Fin n => 2))
    (U : Set (Fin r → Fin 2 → ℂ)) (hU : IsOpen U) (hN : U.Nonempty)
    (A B : Fin 2 → Fin 2 → ℂ)
    (hdA : ∀ j, gram A j j ≠ 0) (hdB : ∀ j, gram B j j ≠ 0)
    (hoA : gram A 0 1 = 0) (hoB : gram B 0 1 = 0)
    (projected : ∀ x ∈ U, ∃ P : Mat2, minor2 P ≠ 0 ∧ ∃ wt : Fin 2 → ℂ,
      changePencil (actualThreePencil e ψ x) P = productColumns (fun j a => wt j * A j a) B) :
    PairD ψ (e (Fin.castAdd r 0)) (e (Fin.castAdd r 1)) := by
  let F (k a b : Fin 2) (w : Fin r → Fin 2) := ψ.amp (tripleFiber e (threeWord k a b) w)
  have he (x : Fin r → Fin 2 → ℂ) :
      (fun k a b => ∑ w, F k a b w * ∏ j, x j (w j)) = actualThreePencil e ψ x := by
    funext k a b
    unfold actualThreePencil
    apply Finset.sum_congr rfl
    intro w _
    exact mul_comm _ _
  obtain ⟨V,W,h⟩ := pair_disagreement_zero_from_invertible_frames F U hU hN A B hdA hdB hoA hoB
    (fun x hx => by rw [he]; exact projected x hx)
  exact pairD_of_fixed_frames_for_every_triple_slice e ψ V W h

/-- Every nonempty spectator patch for the old non-D pair has an actual
triple projection with one invertible physical reduced map. -/
theorem find_invertible_reduced_pencil_in_every_patch {n r : ℕ}
    (e : Fin (3+r) ≃ Fin n) (ψ : PureState (fun _ : Fin n => 2)) (hψ : Genuine ψ)
    (hnd : ¬ PairD ψ (e (Fin.castAdd r 0)) (e (Fin.castAdd r 1)))
    (U : Set (Fin r → Fin 2 → ℂ)) (hU : IsOpen U) (hN : U.Nonempty) :
    ∃ x ∈ U, Function.Injective (reducedB (actualThreePencil e ψ x)) ∨
      Function.Injective (reducedB (swapOutput (actualThreePencil e ψ x))) := by
  by_contra! hn
  obtain ⟨x₀,hx₀,hi,he⟩ := choose_actual_threePencil_in_open_patch e ψ hψ U hU hN
  let K := actualThreePencil e ψ
  have hsame : pencilContract (K x₀) = contractSlices (K x₀) := by
    funext u a b
    apply Finset.sum_congr rfl
    intro i _
    exact mul_comm _ _
  have hI : Function.Injective (pencilContract (K x₀)) := by rwa [hsame]
  obtain ⟨u,hu⟩ := he
  have hex : ∃ u, minor2 (pencilContract (K x₀) u) ≠ 0 := by
    refine ⟨u,?_⟩
    rw [hsame]
    exact hu
  obtain ⟨P,hP,ha,hn0⟩ := exists_nonsingular_leading_change (K x₀) hI hex
  let L x := changePencil (K x) P
  have hL (k a b : Fin 2) : DifferentiableOn ℂ (fun x => L x k a b) U := by
    simp only [L,changePencil,Fin.sum_univ_two]
    exact (((actualThreePencil_differentiable e ψ 0 a b).mul_const _).add
      ((actualThreePencil_differentiable e ψ 1 a b).mul_const _)).differentiableOn
  have hsing x (hx : x ∈ U) : ¬ Function.Injective (reducedB (L x)) ∧
      ¬ Function.Injective (reducedB (swapOutput (L x))) :=
    (originalBothSing_iff_changed _ P hP).mpr (hn x hx)
  have hd : (quadraticMiddle (L x₀ 0) (L x₀ 1))^2 -
      4*minor2 (L x₀ 1)*minor2 (L x₀ 0) ≠ 0 := by
    intro hEq
    exact (hsing x₀ hx₀).1 (double_root_original_injective (L x₀) ha hEq hn0).1
  obtain ⟨V,hVU,hV,hxV,A,B,dA,dB,oA,oB,hAB⟩ :=
    simultaneous_singular_patch_fixed_roots L U hU hL hsing x₀ hx₀ ha hd hn0
  apply hnd
  apply pairD_of_invertible_root_frame_patch e ψ V hV ⟨x₀,hxV⟩ A B dA dB oA oB
  intro x hx
  obtain ⟨q,s,hqs,w,hw⟩ := hAB x hx
  refine ⟨P * pencilRootColumns q s,?_, w,?_⟩
  · rw [minor_change_mul]
    exact mul_ne_zero hP (pencilRootColumns_invertible q s hqs)
  · simpa only [L,changePencil_compose] using hw

end SingleCopyGisin
#print axioms SingleCopyGisin.find_invertible_reduced_pencil_in_every_patch
