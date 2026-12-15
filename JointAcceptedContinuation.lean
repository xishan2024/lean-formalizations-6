module

public import JointAffineSeed

@[expose] public section

namespace SingleCopyGisin.PairPencil
open Matrix Filter SingleCopyGisin.QubitOpening
open scoped Matrix BigOperators

theorem braBloch_scale (c : ℂ) (u : Fin 2 → ℂ) :
    braBloch (fun i => c*u i) = Complex.normSq c • braBloch u := by
  unfold braBloch
  have H : braOuter (fun i => c*u i) = (Complex.normSq c : ℂ) • braOuter u := by
    ext i j
    change (c*u i) * star (c*u j) = (Complex.normSq c:ℂ)*(u i*star (u j))
    rw [StarMul.star_mul, ← Complex.mul_conj]
    simp only [Complex.star_def]
    ring
  rw [H,matrixToBloch_realMul]

theorem pencilContract_scaled (K : Fin 2 → Fin 2 → Fin 2 → ℂ) (c : ℂ) (u : Fin 2 → ℂ) :
    pencilContract K (fun i => c*u i) = (fun a b => c*pencilContract K u a b) := by
  funext a b
  unfold pencilContract
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem some_accepted_transverse_bra
    {E : Type*} [TopologicalSpace E]
    (K : E → Fin 2 → Fin 2 → Fin 2 → ℂ) (η₀ : E)
    (hI : Function.Injective (reducedB (K η₀)))
    (hDet : ∃ x, minor2 (pencilContract (K η₀) x) ≠ 0)
    (U : Set (E × (Fin 2 → ℂ))) (hU : IsOpen U)
    (uᵢ : Fin 2 → ℂ) (hUᵢ : (η₀,uᵢ) ∈ U) (huᵢ : uᵢ 0 ≠ 0) :
    ∃ u : Fin 2 → ℂ, (η₀,u) ∈ U ∧ u 0 ≠ 0 ∧
      minor2 (pencilContract (K η₀) u) ≠ 0 ∧
      (reducedBloch (K η₀) (braBloch u)).2 ≠ 0 ∧
      let x := braBloch u
      let v := (reducedBlochEquiv (K η₀) hI).symm ((1:ℝ),0)
      (∑ j, x.2 j*v.2 j) ≠ x.1*v.1 := by
  let c := uᵢ 0
  let q := uᵢ 1 / c
  let f (z : ℂ) : E × (Fin 2 → ℂ) := (η₀,fun i => c*affineSourceRay z i)
  have hf : Continuous f := by
    apply continuous_const.prodMk
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous (fun _ : ℂ => c*1)
      exact continuous_const
    · change Continuous (fun z : ℂ => c*z)
      exact continuous_const.mul continuous_id
  have eqf : f q = (η₀,uᵢ) := by
    apply Prod.ext
    · rfl
    · funext i
      fin_cases i
      · simp [f,c,affineSourceRay]
      · change c*(uᵢ 1/c) = uᵢ 1
        rw [mul_comm c,div_mul_cancel₀ _ huᵢ]
  have hn : (f ⁻¹' U).Nonempty := ⟨q,by simpa only [Set.mem_preimage,eqf] using hUᵢ⟩
  obtain ⟨z,hz,hdet,hS,ht⟩ := some_affine_every_good (K η₀) hI hDet (f ⁻¹' U) (hU.preimage hf) hn
  let u i := c*affineSourceRay z i
  have hb : braBloch u = (Complex.normSq c*((1+Complex.normSq z)/2)) • sourceChartOfAffine z := by
    rw [show braBloch u = braBloch (fun i => c*affineSourceRay z i) by rfl,braBloch_scale]
    change Complex.normSq c • matrixToBloch (affineProjector z) = _
    rw [affineProjector_chart,smul_smul]
  have hnζ : Complex.normSq c*((1+Complex.normSq z)/2) ≠ 0 :=
    mul_ne_zero (ne_of_gt (Complex.normSq_pos.mpr huᵢ))
      (ne_of_gt (div_pos (by linarith [Complex.normSq_nonneg z]) (by norm_num)))
  refine ⟨u,hz,by simpa [u,affineSourceRay] using huᵢ,?_,?_,?_⟩
  · rw [show u = (fun i => c*affineSourceRay z i) from rfl, pencilContract_scaled]
    have E : minor2 (fun a b => c*pencilContract (K η₀) (affineSourceRay z) a b) =
      c^2*minor2 (pencilContract (K η₀) (affineSourceRay z)) := by simp [minor2]; ring
    rw [E]
    exact mul_ne_zero (pow_ne_zero _ huᵢ) hdet
  · rw [hb,map_smul]
    change (Complex.normSq c*((1+Complex.normSq z)/2)) •
      (reducedBloch (K η₀) (sourceChartOfAffine z)).2 ≠ 0
    exact smul_ne_zero hnζ hS
  · let v := (reducedBlochEquiv (K η₀) hI).symm ((1:ℝ),0)
    change (∑ j,(braBloch u).2 j*v.2 j) ≠ (braBloch u).1*v.1
    rw [hb]
    change (∑ j,(Complex.normSq c*((1+Complex.normSq z)/2)*(sourceChartOfAffine z).2 j)*v.2 j) ≠
      (Complex.normSq c*((1+Complex.normSq z)/2)*(sourceChartOfAffine z).1)*v.1
    simp only [mul_assoc,← Finset.mul_sum]
    intro he
    exact ht (mul_left_cancel₀ hnζ (by simpa only [mul_assoc] using he))

end SingleCopyGisin.PairPencil
#print axioms SingleCopyGisin.PairPencil.some_accepted_transverse_bra
