module

public import QubitOpening

@[expose] public section

namespace SingleCopyGisin.QubitOpening
open scoped BigOperators
open Filter

abbrev RealBloch := ℝ × (Fin 3 → ℝ)

def traceLightCone (z : RealBloch) : Prop :=
  (∑ j, (z.2 j)^2) = z.1^2

/-- Fixing the desired output Bloch vector and solving along its trace
fibre gives a rank-one input in every sufficiently small original patch.
The conclusion is local openness *onto the three output coordinates*, not
only a path of directions. Input positivity is preserved. -/
theorem exists_nearby_physical_source_for_output
    (L : RealBloch ≃L[ℝ] RealBloch) (u : RealBloch)
    (hnull : traceLightCone u) (hp : 0 < u.1)
    (hv : let v := L.symm ((1:ℝ),0)
          (∑ j, u.2 j*v.2 j) ≠ u.1*v.1)
    (N : Set RealBloch) (hN : N ∈ nhds u) :
    ∀ᶠ y in nhds (L u).2, ∃ x ∈ N, 0 < x.1 ∧ traceLightCone x ∧ (L x).2 = y := by
  let y₀ := (L u).2
  let f (y : Fin 3 → ℝ) := L.symm ((L u).1,y)
  let v := L.symm ((1:ℝ),0)
  have hf0 : f y₀ = u := by
    change L.symm ((L u).1,(L u).2) = u
    exact L.symm_apply_apply u
  have hfc : Continuous f := L.symm.continuous.comp (continuous_const.prodMk continuous_id)
  let F (z : (Fin 3 → ℝ) × ℝ) : RealBloch := f z.1+z.2 • v
  have hF : Continuous F := (hfc.comp continuous_fst).add (continuous_snd.smul continuous_const)
  have hF0 : F (y₀,0) = u := by simp [F,hf0]
  let W := {z : (Fin 3 → ℝ) × ℝ | F z ∈ N ∧ 0 < (F z).1}
  have hW : W ∈ nhds (y₀,0) := by
    have HN := hF.continuousAt (x := (y₀,0))
    have hu : {x : RealBloch | 0 < x.1} ∈ nhds u :=
      (isOpen_lt continuous_const continuous_fst).mem_nhds hp
    have H := HN (show N ∩ {x : RealBloch | 0 < x.1} ∈ nhds (F (y₀,0)) by
      rw [hF0]
      exact inter_mem hN hu)
    exact H
  have hR := rank_one_fibre_open y₀ (fun y => (f y).1) (fun _ => v.1) (fun y => (f y).2) (fun _ => v.2)
    (continuous_fst.comp hfc).continuousAt continuousAt_const
    (fun j => ((continuous_apply j).comp (continuous_snd.comp hfc)).continuousAt)
    (fun _ => continuousAt_const)
    (by simpa only [hf0] using! hnull) (by simpa only [hf0] using! hv) W hW
  filter_upwards [hR] with y Hy
  obtain ⟨t,ht,hEq⟩ := Hy
  refine ⟨F (y,t), ht.1,ht.2,hEq,?_⟩
  have hEq := L.apply_symm_apply ((1:ℝ), (0:Fin 3 → ℝ))
  have H0 := L.apply_symm_apply ((L u).1,y)
  change (L (f y + t • v)).2 = y
  rw [ContinuousLinearEquiv.map_add,ContinuousLinearEquiv.map_smul]
  change ((L (f y)).2 + t • (L v).2) = y
  simp only [f,v,H0,hEq,smul_zero,add_zero]

end SingleCopyGisin.QubitOpening
#print axioms SingleCopyGisin.QubitOpening.exists_nearby_physical_source_for_output
