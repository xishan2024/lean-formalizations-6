module

public import OpenReducedPencil

@[expose] public section

namespace SingleCopyGisin
open PairPencil SingleCopyGisin.QubitOpening

noncomputable def orientedThreePencil {n r : ℕ} (e : Fin (3+r) ≃ Fin n)
    (ψ : QubitState n) (flip : Bool) (η : Fin r → Fin 2 → ℂ) :
    Fin 2 → Fin 2 → Fin 2 → ℂ :=
  if flip then swapOutput (actualThreePencil e ψ η) else actualThreePencil e ψ η

theorem continuous_orientedThreePencil {n r : ℕ} (e : Fin (3+r) ≃ Fin n)
    (ψ : QubitState n) (flip : Bool) : Continuous (orientedThreePencil e ψ flip) := by
  apply continuous_pi
  intro k
  apply continuous_pi
  intro a
  apply continuous_pi
  intro b
  cases flip
  · exact (actualThreePencil_differentiable e ψ k a b).continuous
  · exact (actualThreePencil_differentiable e ψ k b a).continuous

theorem exists_oriented_physical_continuation {n r : ℕ}
    (e : Fin (3+r) ≃ Fin n) (ψ : QubitState n) (hψ : Genuine ψ)
    (hnd : ¬ PairD ψ (front0 e) (front1 e))
    (U : Set ((Fin r → Fin 2 → ℂ) × (Fin 2 → ℂ))) (hU : IsOpen U) (hUn : U.Nonempty) :
    ∃ flip : Bool, ∃ η₀ : Fin r → Fin 2 → ℂ,
      Function.Injective (reducedB (orientedThreePencil e ψ flip η₀)) ∧
      ∃ V : Set ((Fin r → Fin 2 → ℂ) × (Fin 2 → ℂ)), IsOpen V ∧ V.Nonempty ∧
        ∀ p ∈ V, p.2 ≠ 0 ∧ ∃ u, (p.1,u) ∈ U ∧ u ≠ 0 ∧
          minor2 (pencilContract (orientedThreePencil e ψ flip p.1) u) ≠ 0 ∧
          let m := matrixToBloch (reducedContract (orientedThreePencil e ψ flip p.1) u)
          let v := fun i => star (p.2 i)
          m.2 ≠ 0 ∧ lowerBloch m.2 = ((2*(braBloch v).1)⁻¹ : ℝ) • braBloch v := by
  let P := Prod.fst '' U
  have hP : IsOpen P := isOpenMap_fst U hU
  obtain ⟨η,hη,h⟩ := find_invertible_reduced_pencil_in_every_patch e ψ hψ hnd P hP
    (hUn.image Prod.fst)
  have hex : ∃ flip, Function.Injective (reducedB (orientedThreePencil e ψ flip η)) := by
    rcases h with h | h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  obtain ⟨flip,hI⟩ := hex
  let K := orientedThreePencil e ψ flip
  have hK : Continuous K := continuous_orientedThreePencil e ψ flip
  let Q := P ∩ {z | Function.Injective (reducedB (K z))}
  have hQ : IsOpen Q := hP.inter (isOpen_injective_reducedB K hK)
  obtain ⟨η₀,hη₀,_,u,hu⟩ := choose_actual_threePencil_in_open_patch e ψ hψ Q hQ
    ⟨η,hη,hI⟩
  have hSame : pencilContract (actualThreePencil e ψ η₀) = contractSlices (actualThreePencil e ψ η₀) := by
    funext u a b
    apply Finset.sum_congr rfl
    intro i _
    exact mul_comm _ _
  have hD : minor2 (pencilContract (actualThreePencil e ψ η₀) u) ≠ 0 := by
    rw [hSame]
    exact hu
  have hDK : ∃ u, minor2 (pencilContract (K η₀) u) ≠ 0 := by
    refine ⟨u,?_⟩
    cases flip
    · exact hD
    · exact (minor2_contract_swap _ _).symm ▸ hD
  obtain ⟨u₀,hu₀,h0⟩ := exists_first_component_nonzero_in_fiber U hU η₀ hη₀.1
  exact ⟨flip,η₀,hη₀.2,joint_continuation_with_target_bra K hK η₀ hη₀.2 hDK U hU u₀ hu₀ h0⟩

end SingleCopyGisin
#print axioms SingleCopyGisin.exists_oriented_physical_continuation
