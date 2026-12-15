module

public import OrthogonalRootFrames

@[expose] public section

namespace SingleCopyGisin.PairPencil
open scoped BigOperators Matrix

theorem pair_disagreement_zero_from_fixed_frame
    {I : Type*} [Fintype I] [DecidableEq I]
    {D : I → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    (ψ : Fin 2 → Fin 2 → Fin 2 → ((i : I) → D i) → ℂ)
    (U : Set ((i : I) → D i → ℂ)) (hU : IsOpen U) (hN : U.Nonempty)
    (A B : Fin 2 → Fin 2 → ℂ)
    (hdA : ∀ j, gram A j j ≠ 0) (hdB : ∀ j, gram B j j ≠ 0)
    (hoA : gram A 0 1 = 0) (hoB : gram B 0 1 = 0)
    (projected : ∀ x ∈ U, ∃ r s : ℂ, r ≠ s ∧ ∃ wt : Fin 2 → ℂ,
      changePencil (fun i a b => ∑ z, ψ i a b z * ∏ k, x k (z k))
        (pencilRootColumns r s) = productColumns (fun j a => wt j * A j a) B) :
    ∃ V W : SingleCopyGisin.Basis 2, ∀ i z p q, p ≠ q →
      pairCoord (fun a => star (V.coef a p)) (fun b => star (W.coef b q))
        (fun a b => ψ i a b z) = 0 := by
  obtain ⟨V,hV⟩ := orthogonal_normalized_root_frame A hdA hoA
  obtain ⟨W,hW⟩ := orthogonal_normalized_root_frame B hdB hoB
  refine ⟨V,W,?_⟩
  intro i z p q hpq
  apply zero_pair_coordinate_of_patch ψ U hU hN A B _ _ _ projected
  intro j
  rw [hV,hW]
  by_cases hp : p=j
  · subst j
    simp [Ne.symm hpq]
  · simp [hp]

end SingleCopyGisin.PairPencil
#print axioms SingleCopyGisin.PairPencil.pair_disagreement_zero_from_fixed_frame
