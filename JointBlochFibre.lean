module

public import LocalBlochOpenness

@[expose] public section

namespace SingleCopyGisin.QubitOpening
open Filter
open scoped BigOperators

theorem jointly_open_rank_one_sources
    {E : Type*} [TopologicalSpace E]
    (η₀ : E) (L : E → RealBloch →ₗ[ℝ] RealBloch)
    (J : E → RealBloch →ₗ[ℝ] RealBloch)
    (u : RealBloch) (hnull : traceLightCone u) (hp : 0 < u.1)
    (hleft : J η₀ (L η₀ u)=u) (hright : ∀ᶠ η in nhds η₀, ∀ x, L η (J η x)=x)
    (htrans : let v := J η₀ ((1:ℝ),0); (∑ j, u.2 j*v.2 j) ≠ u.1*v.1)
    (hcont : ContinuousAt (fun p : E × RealBloch => J p.1 p.2) (η₀,L η₀ u))
    (hcontv : ContinuousAt (fun η => J η ((1:ℝ),0)) η₀)
    (N : Set (E × RealBloch)) (hN : N ∈ nhds (η₀,u)) :
    ∀ᶠ p : E × (Fin 3 → ℝ) in nhds (η₀,(L η₀ u).2),
      ∃ x, (p.1,x) ∈ N ∧ 0 < x.1 ∧ traceLightCone x ∧ (L p.1 x).2 = p.2 := by
  let y₀ := (L η₀ u).2
  let t₀ := (L η₀ u).1
  let z₀ := (η₀,y₀)
  let f (z : E × (Fin 3 → ℝ)) := J z.1 (t₀,z.2)
  let v (z : E × (Fin 3 → ℝ)) := J z.1 ((1:ℝ),0)
  have hf0 : f z₀ = u := hleft
  have hf : ContinuousAt f z₀ := by
    let g : E × (Fin 3 → ℝ) → E × RealBloch := fun z => (z.1,(t₀,z.2))
    have hg : Continuous g := continuous_fst.prodMk (continuous_const.prodMk continuous_snd)
    have H : ContinuousAt (fun p : E × RealBloch => J p.1 p.2) (g z₀) := hcont
    exact H.comp hg.continuousAt
  have hv : ContinuousAt v z₀ := by
    have H : ContinuousAt (fun η => J η ((1:ℝ),0)) z₀.1 := hcontv
    exact H.comp continuous_fst.continuousAt
  let F (zt : (E × (Fin 3 → ℝ)) × ℝ) := f zt.1 + zt.2 • v zt.1
  have hF : ContinuousAt F (z₀,0) := by
    have c1 : ContinuousAt (Prod.fst : (E × (Fin 3 → ℝ)) × ℝ → _) (z₀,0) := continuous_fst.continuousAt
    have c2 : ContinuousAt (Prod.snd : (E × (Fin 3 → ℝ)) × ℝ → _) (z₀,0) := continuous_snd.continuousAt
    have H1 : ContinuousAt (fun zt : (E × (Fin 3 → ℝ)) × ℝ => f zt.1) (z₀,0) := ContinuousAt.comp (g := f) (f := Prod.fst) hf c1
    have H2 : ContinuousAt (fun zt : (E × (Fin 3 → ℝ)) × ℝ => v zt.1) (z₀,0) := ContinuousAt.comp (g := v) (f := Prod.fst) hv c1
    exact H1.add (c2.smul H2)
  have hF₀ : F (z₀,0)=u := by simp [F,hf0]
  let W := {zt : (E × (Fin 3 → ℝ)) × ℝ |
      (zt.1.1,F zt) ∈ N ∧ 0 < (F zt).1}
  have hW : W ∈ nhds (z₀,0) := by
    have C : ContinuousAt (fun zt : (E × (Fin 3 → ℝ)) × ℝ => (zt.1.1,F zt)) (z₀,0) :=
      (continuous_fst.comp continuous_fst).continuousAt.prodMk hF
    have hNW : ∀ᶠ zt in nhds (z₀,(0:ℝ)), (zt.1.1,F zt) ∈ N := C (show N ∈ nhds ((z₀, (0:ℝ)).1.1,F (z₀,0)) from by simpa only [hF₀] using hN)
    have hPW : ∀ᶠ zt in nhds (z₀,(0:ℝ)), 0 < (F zt).1 := (continuous_fst.continuousAt.comp hF)
      (show Set.Ioi 0 ∈ nhds (F (z₀,0)).1 from by rw [hF₀]; exact Ioi_mem_nhds hp)
    exact hNW.and hPW
  have H := rank_one_fibre_open z₀ (fun z => (f z).1) (fun z => (v z).1)
    (fun z => (f z).2) (fun z => (v z).2)
    (continuous_fst.continuousAt.comp hf) (continuous_fst.continuousAt.comp hv)
    (fun j => ((continuous_apply j).comp continuous_snd).continuousAt.comp hf)
    (fun j => ((continuous_apply j).comp continuous_snd).continuousAt.comp hv)
    (by simpa only [hf0] using! hnull)
    (by simpa only [hf0] using htrans) W hW
  have hr' : ∀ᶠ z in nhds z₀, ∀ x, L z.1 (J z.1 x) = x := continuous_fst.continuousAt (x := z₀) hright
  filter_upwards [H,hr'] with z hz hR
  obtain ⟨t,ht,hEq⟩ := hz
  refine ⟨F (z,t),ht.1,ht.2,hEq,?_⟩
  change (L z.1 (f z+t • v z)).2 = z.2
  rw [map_add,map_smul]
  change (L z.1 (f z)).2 + t • (L z.1 (v z)).2 = z.2
  simp only [f,v,hR,smul_zero,add_zero]

end SingleCopyGisin.QubitOpening
#print axioms SingleCopyGisin.QubitOpening.jointly_open_rank_one_sources
