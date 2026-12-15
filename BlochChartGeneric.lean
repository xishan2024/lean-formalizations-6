module

public import BlochLinearMap
public import PairTransversality

@[expose] public section

namespace SingleCopyGisin.PairPencil
open scoped BigOperators Matrix
open SingleCopyGisin.QubitOpening
open Filter

noncomputable def sourceBlochChart (w : ℝ × ℝ) : RealBloch :=
  (1, ![2*w.1/(1+w.1^2+w.2^2),2*w.2/(1+w.1^2+w.2^2),
    (1-w.1^2-w.2^2)/(1+w.1^2+w.2^2)])

theorem sourceBlochChart_light (w : ℝ × ℝ) : traceLightCone (sourceBlochChart w) := by
  have h : (1+w.1^2+w.2^2) ≠ 0 := by positivity
  simp [sourceBlochChart,traceLightCone,Fin.sum_univ_succ,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_fin_one]
  field_simp [h]
  ring

theorem continuous_sourceBlochChart : Continuous sourceBlochChart := by
  apply continuous_const.prodMk
  apply continuous_pi
  intro j
  fin_cases j <;>
    simp [sourceBlochChart,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one] <;>
    exact Continuous.div (by fun_prop) (by fun_prop) (fun _ => by positivity)

theorem sourceBlochChart_transverse (w : ℝ × ℝ) (v : RealBloch) :
    (∑ j, (sourceBlochChart w).2 j * v.2 j) - (sourceBlochChart w).1 * v.1 =
      transverseNumerator v.1 (v.2 0) (v.2 1) (v.2 2) w.1 w.2 / (1+w.1^2+w.2^2) := by
  have h : (1+w.1^2+w.2^2) ≠ 0 := by positivity
  simp [sourceBlochChart,transverseNumerator,Fin.sum_univ_succ,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_fin_one]
  field_simp [h]
  ring

theorem find_transverse_source_in_patch (K : Fin 2 → Fin 2 → Fin 2 → ℂ)
    (hK : Function.Injective (reducedB K)) (w : ℝ × ℝ) (N : Set RealBloch)
    (hN : N ∈ nhds (sourceBlochChart w)) :
    ∃ x ∈ N, traceLightCone x ∧ 0 < x.1 ∧
      let v := (reducedBlochEquiv K hK).symm ((1:ℝ),0)
      (∑ j, x.2 j*v.2 j) ≠ x.1*v.1 := by
  let L := reducedBlochEquiv K hK
  let v := L.symm ((1:ℝ),0)
  have hv : v ≠ 0 := by
    intro hz
    have H := congrArg L hz
    simp [v] at H
  have hv' : ¬(v.1=0 ∧ v.2 0=0 ∧ v.2 1=0 ∧ v.2 2=0) := by
    intro ⟨a,b,c,d⟩
    apply hv
    apply Prod.ext
    · exact a
    · funext j
      fin_cases j <;> assumption
  have hpre : sourceBlochChart ⁻¹' N ∈ nhds w :=
    continuous_sourceBlochChart.continuousAt hN
  obtain ⟨ε,hε,hs⟩ := Metric.mem_nhds_iff.mp hpre
  obtain ⟨r,s,hr,hs',hne⟩ := transverse_chart_dense v.1 (v.2 0) (v.2 1) (v.2 2)
    hv' w.1 w.2 ε hε
  have hdist : (r,s) ∈ Metric.ball w ε := by
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨by simpa [Real.dist_eq] using hr, by simpa [Real.dist_eq] using hs'⟩
  refine ⟨sourceBlochChart (r,s),hs hdist,sourceBlochChart_light _,by simp [sourceBlochChart],?_⟩
  change (∑ j, (sourceBlochChart (r,s)).2 j*v.2 j) ≠ (sourceBlochChart (r,s)).1*v.1
  intro H
  have hzero := sourceBlochChart_transverse (r,s) v
  rw [H,sub_self] at hzero
  exact hne ((div_eq_zero_iff.mp hzero.symm).resolve_right (by positivity))

end SingleCopyGisin.PairPencil
#print axioms SingleCopyGisin.PairPencil.find_transverse_source_in_patch
