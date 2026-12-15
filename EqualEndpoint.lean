module

public import Eq7Chart

@[expose] public section

namespace SingleCopyGisin
open scoped BigOperators

noncomputable def eq7RealRay (θ : ℝ) (i : Fin 2) : ℝ :=
  if i = 0 then Real.sin θ else Real.cos θ

/-- At a repeated Schmidt eigenvalue use an honest finite orthonormal-arc
chain. Both endpoints are exact rays, so their original Schmidt setting
can be reused as one setting. Costs are the actual directed squared
projection mismatch for normalized Schmidt rows. -/
theorem eq7_equal_exact_endpoints
    (q ε : ℝ) (hq : 0 < q) (hε : 0 < ε) :
    ∃ (N : ℕ) (v : ℕ → Fin 2 → ℝ), 0 < N ∧
      v 0 0 = 0 ∧ v 0 1 = 1 ∧ v N 0 = 1 ∧ v N 1 = 0 ∧
      (∀ j, (v j 0)^2+(v j 1)^2 = 1) ∧
      (∑ j ∈ Finset.range N,
        (q*(v j 0*v (j+1) 1-v j 1*v (j+1) 0))^2 /
          (q*(v j 0)^2+q*(v j 1)^2)) < ε := by
  let θ := Real.pi/2
  obtain ⟨N,hN,hcost⟩ := equal_arc_total_small q θ ε hq.le hε
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  let v (j : ℕ) := eq7RealRay ((j:ℝ)*θ/(N:ℝ))
  have norm (j : ℕ) : (v j 0)^2+(v j 1)^2 = 1 := by
    simpa [v,eq7RealRay] using Real.sin_sq_add_cos_sq ((j:ℝ)*θ/(N:ℝ))
  have hlast : (N:ℝ)*θ/(N:ℝ) = θ := by field_simp
  refine ⟨N,v,hN,by simp [v,eq7RealRay],by simp [v,eq7RealRay],
      by simp [v,eq7RealRay,hlast,θ],by simp [v,eq7RealRay,hlast,θ],norm,?_⟩
  have each (j : ℕ) :
      (q*(v j 0*v (j+1) 1-v j 1*v (j+1) 0))^2 /
          (q*(v j 0)^2+q*(v j 1)^2) = q*(Real.sin (θ/(N:ℝ)))^2 := by
    have d : q*(v j 0)^2+q*(v j 1)^2 = q := by
      rw [← mul_add,norm,mul_one]
    have hangle : (j:ℝ)*θ/(N:ℝ) - ((j+1:ℕ):ℝ)*θ/(N:ℝ) = -(θ/(N:ℝ)) := by
      push_cast
      ring
    have hnume : v j 0*v (j+1) 1-v j 1*v (j+1) 0 = -Real.sin (θ/(N:ℝ)) := by
      simp only [v,eq7RealRay,Fin.zero_eta,if_true, if_neg (show (1:Fin 2) ≠ 0 by decide)]
      rw [← Real.sin_sub,hangle,Real.sin_neg]
    rw [d,hnume]
    field_simp [hq.ne'] <;> ring
  simp_rw [each]
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← mul_assoc]
  exact hcost

/-- The finite inverse-orbit chain with its exact final jump to e₀. -/
theorem eq7_strict_exact_endpoint_cost
    (p q ε : ℝ) (hq : 0 < q) (hp : q < p) (hε : 0 < ε) :
    ∃ (N : ℕ) (v : ℕ → ℂ),
      chartCost p q 0 (v 0) +
        (∑ j ∈ Finset.range N, chartCost p q (v j) (v (j+1))) +
        q^2 / (p * ‖v N‖^2 + q) < ε := by
  have hhalf : 0 < ε/2 := by linarith
  obtain ⟨z,hz⟩ := chart_infinity_cost_small p q (ε/2) (hq.trans hp) hq hhalf
  obtain ⟨N,v,hlast,hstart,hchain⟩ := chart_path_finite_target p q hq hp z (ε/2) hhalf
  refine ⟨N,v,?_⟩
  have H : (∑ j ∈ Finset.range N, chartCost p q (v j) (v (j+1))) = 0 := by
    exact Finset.sum_eq_zero fun j hj => hchain j (Finset.mem_range.mp hj)
  rw [H, add_zero, hlast]
  linarith

end SingleCopyGisin
#print axioms SingleCopyGisin.eq7_strict_exact_endpoint_cost
#print axioms SingleCopyGisin.eq7_equal_exact_endpoints
