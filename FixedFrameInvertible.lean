module

public import SingularPatchBridge
public import CommonPivot

@[expose] public section

namespace SingleCopyGisin.PairPencil
open Matrix
open scoped BigOperators Matrix

theorem changePencil_compose (K : Fin 2 → Fin 2 → Fin 2 → ℂ) (P R : Mat2) :
    changePencil (changePencil K P) R = changePencil K (P * R) := by
  funext i a b
  simp only [changePencil,Matrix.mul_apply,Fin.sum_univ_two]
  ring

theorem changePencil_identity (K : Fin 2 → Fin 2 → Fin 2 → ℂ) : changePencil K 1 = K := by
  funext i a b
  fin_cases i <;> simp [changePencil,Matrix.one_apply,Fin.sum_univ_two]

theorem zero_pair_coordinate_inverse (K : Fin 2 → Fin 2 → Fin 2 → ℂ) (P : Mat2)
    (hP : minor2 P ≠ 0) (v w : Fin 2 → ℂ)
    (h : ∀ i, pairCoord v w (changePencil K P i) = 0) :
    ∀ i, pairCoord v w (K i) = 0 := by
  intro i
  have H : K = changePencil (changePencil K P) (invMinor2 P) := by
    rw [changePencil_compose,mul_invMinor2 _ hP,changePencil_identity]
  have E : ∀ K' : Fin 2 → Fin 2 → Fin 2 → ℂ, ∀ Q : Mat2,
      pairCoord v w (changePencil K' Q i) =
        Q 0 i * pairCoord v w (K' 0) + Q 1 i * pairCoord v w (K' 1) := by
    intro K' Q
    simp only [pairCoord,LinearMap.coe_mk,AddHom.coe_mk,changePencil,Fin.sum_univ_two]
    ring
  rw [H,E,h 0,h 1,mul_zero,mul_zero,add_zero]

theorem pair_disagreement_zero_from_invertible_frames
    {I : Type*} [Fintype I] [DecidableEq I]
    {D : I → Type*} [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)]
    (ψ : Fin 2 → Fin 2 → Fin 2 → ((i : I) → D i) → ℂ)
    (U : Set ((i : I) → D i → ℂ)) (hU : IsOpen U) (hN : U.Nonempty)
    (A B : Fin 2 → Fin 2 → ℂ)
    (hdA : ∀ j, gram A j j ≠ 0) (hdB : ∀ j, gram B j j ≠ 0)
    (hoA : gram A 0 1 = 0) (hoB : gram B 0 1 = 0)
    (projected : ∀ x ∈ U, ∃ P : Mat2, minor2 P ≠ 0 ∧ ∃ wt : Fin 2 → ℂ,
      changePencil (fun i a b => ∑ z, ψ i a b z * ∏ k, x k (z k)) P =
        productColumns (fun j a => wt j * A j a) B) :
    ∃ V W : SingleCopyGisin.Basis 2, ∀ i z p q, p ≠ q →
      pairCoord (fun a => star (V.coef a p)) (fun b => star (W.coef b q))
        (fun a b => ψ i a b z) = 0 := by
  obtain ⟨V,hV⟩ := orthogonal_normalized_root_frame A hdA hoA
  obtain ⟨W,hW⟩ := orthogonal_normalized_root_frame B hdB hoB
  refine ⟨V,W,?_⟩
  intro i z p q hpq
  let v a := star (V.coef a p)
  let w b := star (W.coef b q)
  change pairCoord v w _ = 0
  apply disagreement_absent_globally (fun z => pairCoord v w (fun a b => ψ i a b z)) U hU hN
  intro x hx
  let K (i a b : Fin 2) : ℂ := ∑ z, ψ i a b z * ∏ k, x k (z k)
  obtain ⟨P,hP,wt,he⟩ := projected x hx
  change changePencil K P = _ at he
  have hz (j : Fin 2) : pairCoord v w (changePencil K P j) = 0 := by
    rw [he]
    change pairCoord v w (fun a b => (wt j * A j a) * B j b) = 0
    rw [pairCoord_product]
    have H : (∑ a, v a*(wt j * A j a)) = wt j * ∑ a, v a * A j a := by
      simp only [Fin.sum_univ_two]
      ring
    rw [H]
    change wt j * (∑ a, star (V.coef a p)*A j a) *
      (∑ b, star (W.coef b q)*B j b)=0
    rw [hV,hW]
    by_cases h : p=j
    · subst j
      simp [Ne.symm hpq]
    · simp [h]
  have hi := zero_pair_coordinate_inverse K P hP v w hz i
  rw [← hi]
  change (∑ z, (∑ a, ∑ b, v a * w b * ψ i a b z) * ∏ k, x k (z k)) =
      ∑ a, ∑ b, v a * w b * (∑ z, ψ i a b z * ∏ k, x k (z k))
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro z _
  ring

end SingleCopyGisin.PairPencil
#print axioms SingleCopyGisin.PairPencil.pair_disagreement_zero_from_invertible_frames
