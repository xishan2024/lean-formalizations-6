module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic

@[expose] public section

namespace SingleCopyGisin.QubitOpening
open Filter

/-- A trace fibre transverse to the rank-one cone has a root arbitrarily
close to the base point, for all sufficiently nearby parameters. -/
theorem eventually_quadratic_root {Z : Type*} [TopologicalSpace Z] (z₀ : Z)
    (a b c : Z → ℝ) (ha : ContinuousAt a z₀) (hb : ContinuousAt b z₀)
    (hc : ContinuousAt c z₀) (hb0 : b z₀ ≠ 0) (hc0 : c z₀ = 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ z in nhds z₀, ∃ t : ℝ, |t| < ε ∧ a z*t^2+b z*t+c z = 0 := by
  let A := b z₀ * a z₀
  let B := b z₀ ^ 2
  have hB : 0 < B := sq_pos_of_ne_zero hb0
  let T := min (ε/2) (B / (2*(|A|+1)))
  have hT : 0 < T := lt_min (by positivity) (by positivity)
  have hTε : T < ε := (min_le_left _ _).trans_lt (by linarith)
  have hTsmall : T * (2*(|A|+1)) ≤ B := by
    apply (le_div_iff₀ (by positivity : (0:ℝ) < 2*(|A|+1))).mp
    exact min_le_right _ _
  have hTA : T * |A| < B := by
    have h1 := mul_pos hT (show 0 < |A| + 2 by positivity)
    nlinarith
  have hp : 0 < (A*T^2 + B*T) := by
    have h := mul_pos hT (sub_pos.mpr hTA)
    have haa := mul_nonneg (show 0 ≤ A + |A| by linarith [neg_abs_le A]) (sq_nonneg T)
    nlinarith
  have hn : A*(-T)^2 + B*(-T) < 0 := by
    have h := mul_pos hT (sub_pos.mpr hTA)
    have haa := mul_nonneg (sub_nonneg.mpr (le_abs_self A)) (sq_nonneg T)
    nlinarith
  let f (z : Z) (t : ℝ) := b z₀ * (a z*t^2+b z*t+c z)
  have hf (t : ℝ) : ContinuousAt (fun z => f z t) z₀ := by
    dsimp [f]
    exact continuousAt_const.mul (((ha.mul continuousAt_const).add
      (hb.mul continuousAt_const)).add hc)
  have hbase (t : ℝ) : f z₀ t = A*t^2+B*t := by
    dsimp [f, A, B]
    rw [hc0]
    ring
  have hneg : ∀ᶠ z in nhds z₀, f z (-T) < 0 :=
    (tendsto_order.mp (hf (-T))).2 0 (by change f z₀ (-T) < 0; rw [hbase]; exact hn)
  have hpos : ∀ᶠ z in nhds z₀, 0 < f z T :=
    (tendsto_order.mp (hf T)).1 0 (by change 0 < f z₀ T; rw [hbase]; exact hp)
  filter_upwards [hneg, hpos] with z hz₁ hz₂
  have hft : Continuous (f z) := by dsimp [f]; fun_prop
  have hI : -T ≤ T := by linarith
  obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc hI hft.continuousOn
    (show (0:ℝ) ∈ Set.Icc (f z (-T)) (f z T) from ⟨hz₁.le, hz₂.le⟩)
  have hTt := (abs_le.mpr ht : |t| ≤ T)
  exact ⟨t, hTt.trans_lt hTε, (mul_eq_zero.mp ht0).resolve_left hb0⟩

theorem trace_fibre_quadratic (s v : Fin 3 → ℝ) (r u t : ℝ) :
    (∑ j, (s j+t*v j)^2) - (r+t*u)^2 =
    ((∑ j, (v j)^2) - u^2)*t^2 + 2*((∑ j, s j*v j)-r*u)*t +
      ((∑ j, (s j)^2)-r^2) := by
  simp [Fin.sum_univ_succ]
  ring

#print axioms eventually_quadratic_root
#print axioms trace_fibre_quadratic

/-- Keep the source in a specified neighborhood throughout the scalar solve.
For a positive rank-one source, the neighborhood enforces positive trace and
keeps its normalized Bloch ray inside the current open patch. -/
theorem rank_one_fibre_open {Z : Type*} [TopologicalSpace Z] (z₀ : Z)
    (r u : Z → ℝ) (s v : Z → Fin 3 → ℝ)
    (hr : ContinuousAt r z₀) (hu : ContinuousAt u z₀)
    (hs : ∀ j, ContinuousAt (fun z => s z j) z₀)
    (hv : ∀ j, ContinuousAt (fun z => v z j) z₀)
    (hnull : (∑ j, (s z₀ j)^2) = (r z₀)^2)
    (htrans : (∑ j, s z₀ j*v z₀ j) ≠ r z₀*u z₀)
    (U : Set (Z × ℝ)) (hU : U ∈ nhds (z₀,0)) :
    ∀ᶠ z in nhds z₀, ∃ t : ℝ, (z,t) ∈ U ∧
      (∑ j, (s z j+t*v z j)^2) = (r z+t*u z)^2 := by
  let a z := (∑ j, (v z j)^2) - (u z)^2
  let b z := 2*((∑ j, s z j*v z j)-r z*u z)
  let c z := (∑ j, (s z j)^2)-(r z)^2
  have ha : ContinuousAt a z₀ := by
    simp only [a, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    exact (((hv _).pow 2).add (((hv _).pow 2).add ((hv _).pow 2))).sub (hu.pow 2)
  have hb : ContinuousAt b z₀ := by
    simp only [b, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    exact continuousAt_const.mul ((((hs _).mul (hv _)).add
      (((hs _).mul (hv _)).add ((hs _).mul (hv _)))).sub (hr.mul hu))
  have hc : ContinuousAt c z₀ := by
    simp only [c, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    exact (((hs _).pow 2).add (((hs _).pow 2).add ((hs _).pow 2))).sub (hr.pow 2)
  have hb0 : b z₀ ≠ 0 := mul_ne_zero (by norm_num) (sub_ne_zero.mpr htrans)
  have hc0 : c z₀ = 0 := sub_eq_zero.mpr hnull
  rw [nhds_prod_eq] at hU
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := Filter.mem_prod_iff.mp hU
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp hQ
  filter_upwards [hP, eventually_quadratic_root z₀ a b c ha hb hc hb0 hc0 ε hε]
    with z hz H
  obtain ⟨t,ht,heq⟩ := H
  refine ⟨t, hPQ ⟨hz, he (by simpa [Metric.mem_ball, Real.dist_eq] using ht)⟩, ?_⟩
  apply sub_eq_zero.mp
  rw [trace_fibre_quadratic]
  exact heq

#print axioms rank_one_fibre_open

end SingleCopyGisin.QubitOpening

