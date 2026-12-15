module

public import JointAcceptedContinuation

@[expose] public section

namespace SingleCopyGisin.PairPencil
open Matrix Filter SingleCopyGisin.QubitOpening
open scoped Matrix BigOperators

theorem continuous_pencilContract_minor
    {E : Type*} [TopologicalSpace E]
    (K : E → Fin 2 → Fin 2 → Fin 2 → ℂ) (hK : Continuous K) :
    Continuous (fun p : E × (Fin 2 → ℂ) => minor2 (pencilContract (K p.1) p.2)) := by
  have C (i a b : Fin 2) : Continuous (fun p : E × (Fin 2 → ℂ) => K p.1 i a b) :=
    ((continuous_apply b).comp ((continuous_apply a).comp ((continuous_apply i).comp hK))).comp continuous_fst
  have H (a b : Fin 2) : Continuous (fun p : E × (Fin 2 → ℂ) => pencilContract (K p.1) p.2 a b) :=
    continuous_finset_sum _ (fun i _ => (C i a b).mul ((continuous_apply i).comp continuous_snd))
  exact ((H 0 0).mul (H 1 1)).sub ((H 0 1).mul (H 1 0))

theorem joint_continuation_with_invertible_pair
    {E : Type*} [TopologicalSpace E]
    (K : E → Fin 2 → Fin 2 → Fin 2 → ℂ) (hK : Continuous K)
    (η₀ : E) (hI : Function.Injective (reducedB (K η₀)))
    (hDet : ∃ x, minor2 (pencilContract (K η₀) x) ≠ 0)
    (U : Set (E × (Fin 2 → ℂ))) (hU : IsOpen U)
    (uᵢ : Fin 2 → ℂ) (hUᵢ : (η₀,uᵢ) ∈ U) (huᵢ : uᵢ 0 ≠ 0) :
    ∃ V : Set (E × (Fin 2 → ℂ)), IsOpen V ∧ V.Nonempty ∧
      ∀ p ∈ V, p.2 ≠ 0 ∧
        ∃ u, (p.1,u) ∈ U ∧ u ≠ 0 ∧ minor2 (pencilContract (K p.1) u) ≠ 0 ∧
          let m := matrixToBloch (reducedContract (K p.1) u);
          m.2 ≠ 0 ∧ lowerBloch m.2 = ((2*(braBloch p.2).1)⁻¹ : ℝ) • braBloch p.2 := by
  obtain ⟨u₀,hU₀,hu₀,hD,hY,hT⟩ := some_accepted_transverse_bra K η₀ hI hDet U hU uᵢ hUᵢ huᵢ
  let U' := U ∩ {p | minor2 (pencilContract (K p.1) p.2) ≠ 0}
  have hU'o : IsOpen U' := hU.inter (isOpen_ne_fun (continuous_pencilContract_minor K hK) continuous_const)
  have hU'0 : U' ∈ nhds (η₀,u₀) := hU'o.mem_nhds ⟨hU₀,hD⟩
  obtain ⟨v₀,hv₀,h⟩ := joint_physical_bra_continuation K hK η₀ hI u₀ hu₀ hT hY U' hU'0
  obtain ⟨V,hV,ho,hV₀⟩ := mem_nhds_iff.mp h
  refine ⟨V,ho,⟨(η₀,v₀),hV₀⟩,?_⟩
  intro p hp
  obtain ⟨hP,u,hm,hu,hM⟩ := hV hp
  exact ⟨hP,u,hm.1,hu,hm.2,hM⟩

end SingleCopyGisin.PairPencil
#print axioms SingleCopyGisin.PairPencil.joint_continuation_with_invertible_pair
