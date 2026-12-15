module

public import JointPhysicalContinuation
public import AffineProjectorChart

@[expose] public section

namespace SingleCopyGisin.PairPencil
open Matrix Filter SingleCopyGisin.QubitOpening
open scoped Matrix BigOperators

theorem affine_spatial_transversality_dense (v : RealBloch) (hv : v ≠ 0) :
    Dense {z : ℂ | (∑ j,(sourceChartOfAffine z).2 j*v.2 j) ≠ (sourceChartOfAffine z).1*v.1} := by
  apply dense_iff_inter_open.mpr
  intro U ho hn
  obtain ⟨w,hw⟩ := hn
  let f : ℝ × ℝ → ℂ := fun p => (p.1:ℂ)-(p.2:ℂ)*Complex.I
  have hf : Continuous f := Complex.continuous_ofReal.comp continuous_fst |>.sub
    ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  let p := (w.re,-w.im)
  have pe : f p = w := by
    apply Complex.ext <;> simp [f,p,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im]
  have hp : f p ∈ U := pe.symm ▸ hw
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp (hf.continuousAt (x := p) (ho.mem_nhds hp))
  have H : ¬(v.1=0 ∧ v.2 0=0 ∧ v.2 1=0 ∧ v.2 2=0) := by
    rintro ⟨h0,h1,h2,h3⟩
    apply hv
    apply Prod.ext
    · exact h0
    · funext i
      fin_cases i <;> assumption
  obtain ⟨a,b,ha,hb,h⟩ := transverse_chart_dense v.1 (v.2 0) (v.2 1) (v.2 2) H p.1 p.2 ε hε
  have hb' : (a,b) ∈ Metric.ball p ε := by
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨by simpa [Real.dist_eq] using ha,by simpa [Real.dist_eq] using hb⟩
  refine ⟨f (a,b), ?_⟩
  have Tr : sourceChartOfAffine (f (a,b)) = sourceBlochChart (a,b) := by simp [sourceChartOfAffine,f,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im]
  have E := sourceBlochChart_transverse (a,b) v
  have hnz : transverseNumerator v.1 (v.2 0) (v.2 1) (v.2 2) a b /
    (1+a^2+b^2) ≠ 0 := div_ne_zero h (by positivity)
  refine ⟨hBall hb',?_⟩
  change (∑ j,(sourceChartOfAffine (f (a,b))).2 j*v.2 j) ≠ (sourceChartOfAffine (f (a,b))).1*v.1
  rw [Tr]
  apply sub_ne_zero.mp
  rw [E]
  exact hnz

theorem continuous_sourceChartOfAffine : Continuous sourceChartOfAffine :=
  continuous_sourceBlochChart.comp (Complex.continuous_re.prodMk Complex.continuous_im.neg)

theorem transversality_affine_isOpen (v : RealBloch) :
    IsOpen {z : ℂ | (∑ j,(sourceChartOfAffine z).2 j*v.2 j) ≠ (sourceChartOfAffine z).1*v.1} := by
  apply isOpen_ne_fun
  · exact continuous_finset_sum _ (fun j _ =>
      (((continuous_apply j).comp (continuous_snd.comp continuous_sourceChartOfAffine)).mul continuous_const))
  · exact (continuous_fst.comp continuous_sourceChartOfAffine).mul continuous_const

theorem some_affine_every_good (K : Fin 2 → Fin 2 → Fin 2 → ℂ)
    (hK : Function.Injective (reducedB K))
    (hDet : ∃ x, minor2 (pencilContract K x) ≠ 0)
    (U : Set ℂ) (ho : IsOpen U) (hn : U.Nonempty) :
    ∃ z ∈ U, minor2 (pencilContract K (affineSourceRay z)) ≠ 0 ∧
      (reducedBloch K (sourceChartOfAffine z)).2 ≠ 0 ∧
      let v := (reducedBlochEquiv K hK).symm ((1:ℝ),0)
      (∑ j,(sourceChartOfAffine z).2 j*v.2 j) ≠ (sourceChartOfAffine z).1*v.1 := by
  let L := reducedBlochEquiv K hK
  let v := L.symm ((1:ℝ),0)
  have hv : v ≠ 0 := by
    intro h
    have H := congrArg L h
    simp [v] at H
  let T := {z : ℂ | (∑ j,(sourceChartOfAffine z).2 j*v.2 j) ≠ (sourceChartOfAffine z).1*v.1}
  have Ho : IsOpen T := transversality_affine_isOpen v
  have Hn := (dense_iff_inter_open.mp (affine_spatial_transversality_dense v hv)) U ho hn
  obtain ⟨z,hz⟩ := dense_iff_inter_open.mp (affine_good_trace_and_minor_dense K hK hDet)
    (U ∩ T) (ho.inter Ho) Hn
  exact ⟨z,hz.1.1,hz.2.1,hz.2.2,hz.1.2⟩

end SingleCopyGisin.PairPencil
#print axioms SingleCopyGisin.PairPencil.some_affine_every_good
