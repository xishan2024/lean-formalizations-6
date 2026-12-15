module

public import ActualPencilOpen
public import JointBlochFibre
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

namespace SingleCopyGisin.PairPencil
open Matrix Filter
open SingleCopyGisin.QubitOpening
open scoped BigOperators Matrix

noncomputable def blochFin : RealBloch ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun x := Fin.cons x.1 x.2
  invFun x := (x 0,Fin.tail x)
  map_add' x y := by funext j; refine Fin.cases ?_ (fun i => ?_) j <;> simp
  map_smul' r x := by funext j; refine Fin.cases ?_ (fun i => ?_) j <;> simp
  left_inv x := by simp
  right_inv x := by simp

theorem continuous_blochFin : Continuous blochFin := by
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [blochFin,LinearEquiv.coe_mk,Fin.cons_zero] using! (continuous_fst : Continuous (Prod.fst : RealBloch → ℝ))
  · simpa only [blochFin,LinearEquiv.coe_mk,Fin.cons_succ] using! (continuous_apply j).comp
      (continuous_snd : Continuous (Prod.snd : RealBloch → Fin 3 → ℝ))

theorem continuous_blochFin_symm : Continuous blochFin.symm := by
  exact (continuous_apply 0).prodMk (continuous_pi fun i => continuous_apply i.succ)

noncomputable def blochMat (K : Fin 2 → Fin 2 → Fin 2 → ℂ) : Matrix (Fin 4) (Fin 4) ℝ :=
  LinearMap.toMatrix' (blochFin.toLinearMap.comp ((reducedBloch K).comp blochFin.symm.toLinearMap))

theorem continuous_blochMat : Continuous blochMat := by
  apply continuous_matrix
  intro i j
  let x := blochFin.symm (Pi.single j (1:ℝ))
  simp only [blochMat,LinearMap.toMatrix'_apply,LinearMap.comp_apply,LinearEquiv.coe_coe]
  change Continuous (fun K => blochFin (reducedBloch K x) i)
  have C : Continuous (fun K => reducedBloch K x) := by
    apply Continuous.prodMk
    · change Continuous (fun K => (matrixToBloch (reduceMatrix K (hermEntry (blochToHerm x)))).1)
      simp [matrixToBloch,hermToBloch,reduceMatrix,Fin.sum_univ_two,Complex.star_def]
      fun_prop
    · apply continuous_pi
      intro k
      change Continuous (fun K => (matrixToBloch (reduceMatrix K (hermEntry (blochToHerm x)))).2 k)
      fin_cases k <;>
        simp [matrixToBloch,hermToBloch,reduceMatrix,Fin.sum_univ_two,Complex.star_def,
          Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one] <;> fun_prop
  exact (continuous_apply i).comp (continuous_blochFin.comp C)

noncomputable def inverseReducedBloch (K : Fin 2 → Fin 2 → Fin 2 → ℂ) :
    RealBloch →ₗ[ℝ] RealBloch :=
    blochFin.symm.toLinearMap.comp ((Matrix.toLin' (blochMat K)⁻¹).comp blochFin.toLinearMap)

theorem blochMat_nonsingular (K : Fin 2 → Fin 2 → Fin 2 → ℂ)
    (hK : Function.Injective (reducedB K)) : (blochMat K).det ≠ 0 := by
  let J := blochFin.symm.trans ((reducedBlochEquiv K hK).toLinearEquiv.symm.trans blochFin)
  let L := blochFin.symm.trans ((reducedBlochEquiv K hK).toLinearEquiv.trans blochFin)
  have H : J.toLinearMap.comp L.toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    intro x
    change blochFin ((reducedBlochEquiv K hK).symm
      (blochFin.symm (blochFin ((reducedBlochEquiv K hK) (blochFin.symm x))))) = x
    rw [LinearEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply,LinearEquiv.apply_symm_apply]
  have g := congrArg LinearMap.toMatrix' H
  rw [LinearMap.toMatrix'_comp,LinearMap.toMatrix'_id] at g
  exact (Matrix.isUnit_det_of_left_inverse
    (show LinearMap.toMatrix' J.toLinearMap * blochMat K = 1 from g)).ne_zero

theorem bloch_inverse_matrix_left (K : Fin 2 → Fin 2 → Fin 2 → ℂ)
    (hK : (blochMat K).det ≠ 0) (x : RealBloch) :
    inverseReducedBloch K (reducedBloch K x) = x := by
  have HL := Matrix.toLin'_toMatrix' (blochFin.toLinearMap.comp
    ((reducedBloch K).comp blochFin.symm.toLinearMap))
  have HG := congrArg (fun f : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) => f (blochFin x)) HL
  change Matrix.toLin' (blochMat K) (blochFin x) = blochFin
    (reducedBloch K (blochFin.symm (blochFin x))) at HG
  rw [LinearEquiv.symm_apply_apply] at HG
  change blochFin.symm (Matrix.toLin' (blochMat K)⁻¹ (blochFin (reducedBloch K x))) = x
  rw [← HG,← LinearMap.comp_apply,← Matrix.toLin'_mul,Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr hK),Matrix.toLin'_one,LinearMap.id_apply,LinearEquiv.symm_apply_apply]

theorem bloch_inverse_matrix_right (K : Fin 2 → Fin 2 → Fin 2 → ℂ)
    (hK : (blochMat K).det ≠ 0) (x : RealBloch) :
    reducedBloch K (inverseReducedBloch K x) = x := by
  apply blochFin.injective
  have HL := Matrix.toLin'_toMatrix' (blochFin.toLinearMap.comp
    ((reducedBloch K).comp blochFin.symm.toLinearMap))
  have HG := congrArg (fun f : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) =>
    f (Matrix.toLin' (blochMat K)⁻¹ (blochFin x))) HL
  change Matrix.toLin' (blochMat K) (Matrix.toLin' (blochMat K)⁻¹ (blochFin x)) =
    blochFin (reducedBloch K (inverseReducedBloch K x)) at HG
  rw [← HG,← LinearMap.comp_apply,← Matrix.toLin'_mul,Matrix.mul_nonsing_inv _
    (isUnit_iff_ne_zero.mpr hK),Matrix.toLin'_one,LinearMap.id_apply]

theorem inverse_near_pencil {E : Type*} [TopologicalSpace E]
    (K : E → Fin 2 → Fin 2 → Fin 2 → ℂ) (hK : Continuous K)
    (η₀ : E) (hdet : (blochMat (K η₀)).det ≠ 0) :
    (∀ᶠ η in nhds η₀, (blochMat (K η)).det ≠ 0) ∧
    ∀ x₀, ContinuousAt (fun p : E × RealBloch => inverseReducedBloch (K p.1) p.2) (η₀,x₀) := by
  let A := blochMat ∘ K
  have hA : Continuous A := continuous_blochMat.comp hK
  have hI : ContinuousAt Ring.inverse (A η₀).det := by
    rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ hdet
  have hAi : ContinuousAt (fun η => (A η)⁻¹) η₀ :=
    (continuousAt_matrix_inv (A η₀) hI).comp hA.continuousAt
  refine ⟨hA.matrix_det.continuousAt.eventually_mem (isOpen_ne.mem_nhds hdet),?_⟩
  intro x₀
  have h₁ : ContinuousAt (fun p : E × RealBloch => (A p.1)⁻¹) (η₀,x₀) :=
    ContinuousAt.comp (g := fun η => (A η)⁻¹) (f := Prod.fst) hAi continuous_fst.continuousAt
  have h₂ : ContinuousAt (fun p : E × RealBloch => blochFin p.2) (η₀,x₀) :=
    continuous_blochFin.continuousAt.comp continuous_snd.continuousAt
  have H : Continuous (fun (p : Matrix (Fin 4) (Fin 4) ℝ × (Fin 4 → ℝ)) => p.1 *ᵥ p.2) := by
    apply continuous_pi
    intro i
    change Continuous (fun p : Matrix (Fin 4) (Fin 4) ℝ × (Fin 4 → ℝ) => ∑ j, p.1 i j*p.2 j)
    exact continuous_finset_sum _ fun j _ =>
      ((continuous_fst.matrix_elem i j).mul ((continuous_apply j).comp continuous_snd))
  have V := H.continuousAt.comp (h₁.prodMk h₂)
  have R := continuous_blochFin_symm.continuousAt.comp V
  simpa only [inverseReducedBloch,LinearMap.comp_apply,LinearEquiv.coe_coe,Matrix.toLin'_apply] using! R

end SingleCopyGisin.PairPencil
#print axioms SingleCopyGisin.PairPencil.inverse_near_pencil

namespace SingleCopyGisin.PairPencil
open Filter SingleCopyGisin.QubitOpening
open scoped BigOperators Matrix

theorem actual_joint_projected_bloch_patch
    {E : Type*} [TopologicalSpace E]
    (K : E → Fin 2 → Fin 2 → Fin 2 → ℂ) (hK : Continuous K)
    (η₀ : E) (hinj : Function.Injective (reducedB (K η₀)))
    (x : RealBloch) (hl : traceLightCone x) (hp : 0 < x.1)
    (htrans : let v := (reducedBlochEquiv (K η₀) hinj).symm ((1:ℝ),0)
      (∑ j, x.2 j*v.2 j) ≠ x.1*v.1)
    (N : Set (E × RealBloch)) (hN : N ∈ nhds (η₀,x)) :
    ∀ᶠ p : E × (Fin 3 → ℝ) in nhds (η₀,(reducedBloch (K η₀) x).2),
      ∃ z, (p.1,z) ∈ N ∧ ∃ u : Fin 2 → ℂ,
        (∀ i j, hermEntry (blochToHerm z) i j = u i*star (u j)) ∧
        (matrixToBloch (reducedContract (K p.1) u)).2 = p.2 := by
  have hdet := blochMat_nonsingular (K η₀) hinj
  obtain ⟨hd,hc⟩ := inverse_near_pencil K hK η₀ hdet
  have hJ (y : RealBloch) :
      inverseReducedBloch (K η₀) y = (reducedBlochEquiv (K η₀) hinj).symm y := by
    apply reducedBloch_injective (K η₀) hinj
    rw [bloch_inverse_matrix_right (K η₀) hdet]
    exact ((reducedBlochEquiv (K η₀) hinj).apply_symm_apply y).symm
  have Hr : ∀ᶠ η in nhds η₀, ∀ y, reducedBloch (K η) (inverseReducedBloch (K η) y) = y :=
    hd.mono fun _ h y => bloch_inverse_matrix_right _ h y
  have hcv : ContinuousAt (fun η => inverseReducedBloch (K η) ((1:ℝ),0)) η₀ := by
    let g (η : E) : E × RealBloch := (η,((1:ℝ),0))
    have H : Continuous g := continuous_id.prodMk continuous_const
    exact (hc ((1:ℝ),0)).comp (f := g) H.continuousAt
  have HH := jointly_open_rank_one_sources η₀ (fun η => reducedBloch (K η))
    (fun η => inverseReducedBloch (K η)) x hl hp
    (bloch_inverse_matrix_left (K η₀) hdet x) Hr
    (by simpa only [hJ] using htrans) (hc _) hcv N hN
  filter_upwards [HH] with p h
  obtain ⟨z,hz,hzp,hzl,hE⟩ := h
  obtain ⟨u,hu⟩ := physical_source_of_bloch z hzl hzp
  refine ⟨z,hz,u,hu,?_⟩
  have H : (hermEntry (blochToHerm z) : Mat2) = fun i j => u i*star (u j) := by
    funext i j
    exact hu i j
  change (matrixToBloch (reduceMatrix (K p.1) (hermEntry (blochToHerm z)))).2 = p.2 at hE
  rwa [H,reducedContract_identity] at hE

end SingleCopyGisin.PairPencil
#print axioms SingleCopyGisin.PairPencil.actual_joint_projected_bloch_patch
