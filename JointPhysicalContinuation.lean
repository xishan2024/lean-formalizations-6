module

public import BraLiftAtExisting

@[expose] public section

namespace SingleCopyGisin.PairPencil
open Matrix Filter SingleCopyGisin.QubitOpening
open scoped BigOperators Matrix

/-- A fixed accepted source bra neighborhood maps onto a neighborhood of
    target low-eigenvalue rays, jointly with all the other bras. -/
theorem joint_physical_bra_continuation
    {E : Type*} [TopologicalSpace E]
    (K : E → Fin 2 → Fin 2 → Fin 2 → ℂ) (hK : Continuous K)
    (η₀ : E) (hI : Function.Injective (reducedB (K η₀)))
    (u₀ : Fin 2 → ℂ) (hu₀ : u₀ 0 ≠ 0)
    (htrans : let x := braBloch u₀; let v := (reducedBlochEquiv (K η₀) hI).symm ((1:ℝ),0)
      (∑ j, x.2 j*v.2 j) ≠ x.1*v.1)
    (hY : (reducedBloch (K η₀) (braBloch u₀)).2 ≠ 0)
    (U : Set (E × (Fin 2 → ℂ))) (hU : U ∈ nhds (η₀,u₀)) :
    ∃ v₀ : Fin 2 → ℂ, v₀ ≠ 0 ∧
      ∀ᶠ p : E × (Fin 2 → ℂ) in nhds (η₀,v₀), p.2 ≠ 0 ∧
        ∃ u, (p.1,u) ∈ U ∧ u ≠ 0 ∧
          let m := matrixToBloch (reducedContract (K p.1) u);
          m.2 ≠ 0 ∧ lowerBloch m.2 = ((2*(braBloch p.2).1)⁻¹ : ℝ) • braBloch p.2 := by
  let x₀ := braBloch u₀
  let y₀ := (reducedBloch (K η₀) x₀).2
  have hy₀ : y₀ ≠ 0 := hY
  let s := blochRadius y₀
  have hs : 0 < s := blochRadius_pos hy₀
  obtain ⟨v₀,hv₀⟩ := exact_lower_bloch_projector y₀ hy₀
  have hvEq : braOuter v₀ = hermEntry (blochToHerm (lowerBloch y₀)) := by
    funext i j; exact (hv₀ i j).symm
  obtain ⟨hvN,hvTarget⟩ := targetBloch_at_projector y₀ hy₀ v₀ hvEq
  obtain ⟨hx₀,q,hq,hqLift⟩ := braLiftExistsAt u₀ hu₀
  have hU₀ : u₀ ≠ 0 := fun h => hu₀ (congrFun h 0)
  let N := {p : E × RealBloch | (p.1,braLiftZero q p.2) ∈ U ∧ 0 < p.2.1+p.2.2 2}
  have hN : N ∈ nhds (η₀,x₀) := by
    have hC : ContinuousAt (fun p : E × RealBloch => (p.1,braLiftZero q p.2)) (η₀,x₀) :=
      continuous_fst.continuousAt.prodMk (ContinuousAt.comp (g := braLiftZero q) (f := Prod.snd) (braLiftZero_continuousAt q x₀ hx₀) continuous_snd.continuousAt)
    have Hc : ∀ᶠ p : E × RealBloch in nhds (η₀,x₀), (p.1,braLiftZero q p.2) ∈ U :=
      hC (show U ∈ nhds (η₀,braLiftZero q x₀) from by rw [hqLift]; exact hU)
    have C : Continuous (fun p : E × RealBloch => p.2.1+p.2.2 2) :=
      (continuous_fst.comp continuous_snd).add ((continuous_apply 2).comp (continuous_snd.comp continuous_snd))
    have hP : ∀ᶠ p : E × RealBloch in nhds (η₀,x₀), 0 < p.2.1+p.2.2 2 :=
      C.continuousAt (Ioi_mem_nhds hx₀)
    exact Hc.and hP
  have hdet := blochMat_nonsingular (K η₀) hI
  obtain ⟨hd,hc⟩ := inverse_near_pencil K hK η₀ hdet
  have hJ (y : RealBloch) :
      inverseReducedBloch (K η₀) y = (reducedBlochEquiv (K η₀) hI).symm y := by
    apply reducedBloch_injective (K η₀) hI
    rw [bloch_inverse_matrix_right (K η₀) hdet]
    exact ((reducedBlochEquiv (K η₀) hI).apply_symm_apply y).symm
  have Hr : ∀ᶠ η in nhds η₀, ∀ y, reducedBloch (K η) (inverseReducedBloch (K η) y) = y :=
    hd.mono fun _ h y => bloch_inverse_matrix_right _ h y
  have hcv : ContinuousAt (fun η => inverseReducedBloch (K η) ((1:ℝ),0)) η₀ := by
    let g (η : E) : E × RealBloch := (η,((1:ℝ),0))
    have H : Continuous g := continuous_id.prodMk continuous_const
    exact (hc ((1:ℝ),0)).comp (f := g) H.continuousAt
  have H := jointly_open_rank_one_sources η₀ (fun η => reducedBloch (K η))
    (fun η => inverseReducedBloch (K η)) x₀ (braBloch_light u₀) (braBloch_trace_pos u₀ hU₀)
    (bloch_inverse_matrix_left (K η₀) hdet x₀) Hr
    (by simpa only [hJ] using htrans) (hc _) hcv N hN
  let f (p : E × (Fin 2 → ℂ)) := (p.1,targetBlochVector s p.2)
  have hF : ContinuousAt f (η₀,v₀) := continuous_fst.continuousAt.prodMk
    (ContinuousAt.comp (g := targetBlochVector s) (f := Prod.snd)
      (continuous_targetBlochVector s v₀ hvN) continuous_snd.continuousAt)
  have hF₀ : f (η₀,v₀) = (η₀,y₀) := by
    change (η₀,targetBlochVector (blochRadius y₀) v₀)=(η₀,y₀)
    rw [hvTarget]
  have HH : ∀ᶠ p in nhds (η₀,v₀), ∃ z, (p.1,z) ∈ N ∧ 0 < z.1 ∧ traceLightCone z ∧
      (reducedBloch (K p.1) z).2 = targetBlochVector s p.2 :=
    hF (by rw [hF₀]; exact H)
  have hv' : ∀ᶠ p : E × (Fin 2 → ℂ) in nhds (η₀,v₀), p.2 ≠ 0 :=
    (continuous_snd.continuousAt (x := (η₀,v₀))).eventually_mem (isOpen_ne.mem_nhds hvN)
  refine ⟨v₀,hvN,?_⟩
  filter_upwards [HH,hv'] with p Hs Hp
  obtain ⟨z,hN',hP,hCone,hV⟩ := Hs
  let u := braLiftZero q z
  have hS : braOuter u = hermEntry (blochToHerm z) :=
    braLiftZero_recovers z hN'.2 hCone q hq
  have hu : u ≠ 0 := by
    intro hz'
    have C := congrFun (congrFun hS 0) 0
    rw [hz'] at C
    have E : (0:ℂ) = ((z.1+z.2 2:ℝ):ℂ) := by simpa [braOuter,hermEntry,blochToHerm] using C
    exact hN'.2.ne' (Complex.ofReal_injective E.symm)
  have e : (matrixToBloch (reducedContract (K p.1) u)).2 = targetBlochVector s p.2 := by
    change (matrixToBloch (reduceMatrix (K p.1) (hermEntry (blochToHerm z)))).2 = _ at hV
    rw [← hS] at hV
    change (matrixToBloch (reduceMatrix (K p.1) (fun i j => u i * star (u j)))).2 = _ at hV
    rwa [reducedContract_identity] at hV
  refine ⟨Hp,u,hN'.1,hu,?_⟩
  dsimp only
  rw [e]
  refine ⟨?_,targetBloch_lower_projector s p.2 Hp hs⟩
  intro hz
  have C := targetBlochVector_radius s p.2 Hp hs
  rw [hz,show blochRadius 0 = 0 by simp [blochRadius]] at C
  exact hs.ne' C.symm

end SingleCopyGisin.PairPencil
#print axioms SingleCopyGisin.PairPencil.joint_physical_bra_continuation
