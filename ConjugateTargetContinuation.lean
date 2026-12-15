module

public import ActualChartFromRaw

@[expose] public section

namespace SingleCopyGisin.PairPencil
open SingleCopyGisin.QubitOpening

/-- The open target chart is expressed in physical bras; the reduced
projector chart uses the conjugate ket. -/
theorem joint_continuation_with_target_bra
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
          let v := fun i => star (p.2 i)
          m.2 ≠ 0 ∧ lowerBloch m.2 = ((2*(braBloch v).1)⁻¹ : ℝ) • braBloch v := by
  obtain ⟨V,hVo,⟨p₀,hp₀⟩,hV⟩ :=
    joint_continuation_with_invertible_pair K hK η₀ hI hDet U hU uᵢ hUᵢ huᵢ
  let f (p : E × (Fin 2 → ℂ)) : E × (Fin 2 → ℂ) := (p.1,fun i => star (p.2 i))
  have hf : Continuous f := continuous_fst.prodMk (continuous_pi (fun i =>
    continuous_star.comp ((continuous_apply i).comp continuous_snd)))
  have hff (p : E × (Fin 2 → ℂ)) : f (f p) = p := by
    obtain ⟨p,v⟩ := p
    simp [f,star_star]
  refine ⟨f ⁻¹' V,hVo.preimage hf,⟨f p₀,?_⟩,?_⟩
  · change f (f p₀) ∈ V
    rwa [hff]
  · intro p hp
    have H := hV (f p) hp
    refine ⟨?_,H.2⟩
    intro hz
    exact H.1 (by ext i; simp [f,hz])

end SingleCopyGisin.PairPencil
#print axioms SingleCopyGisin.PairPencil.joint_continuation_with_target_bra
