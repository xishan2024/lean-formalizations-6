module

public import RankEq7Unit

@[expose] public section

namespace SingleCopyGisin
open scoped BigOperators
open HighRank

abbrev ProjectiveOutcome (k : ℕ) := Basis k × Fin k

def ProjectiveOutcome.ray {k : ℕ} (B : ProjectiveOutcome k) (z : Fin k) : ℂ :=
  B.1.coef z B.2

noncomputable def ProjectiveOutcome.cost {k : ℕ} (p : Fin k → ℝ) (B C : ProjectiveOutcome k) : ℝ :=
  schmidtCost p B.ray C.1 C.2

noncomputable def schmidtEndpoint {k : ℕ} (i : Fin k) : ProjectiveOutcome k :=
  ⟨computationalBasis k,i⟩

noncomputable def strictChartOutcome {k : ℕ} (a b : Fin k) (hab : a ≠ b) (z : ℂ) :
    ProjectiveOutcome k := ⟨chartPhysicalBasis a b hab z,a⟩

theorem strictChartOutcome_ray {k : ℕ} (a b : Fin k) (hab : a ≠ b) (z : ℂ) :
    (strictChartOutcome a b hab z).ray = eq7Embed a b (chartRay z) :=
  chartPhysicalBasis_ray a b hab z

theorem strictChartOutcome_mass_pos {k : ℕ} (p : Fin k → ℝ) (a b : Fin k) (hab : a ≠ b)
    (hp : 0 ≤ p a) (hq : 0 < p b) (z : ℂ) :
    0 < schmidtMass p (strictChartOutcome a b hab z).ray := by
  rw [strictChartOutcome_ray,eq7_embed_mass p a b hab,chart_mass]
  positivity

theorem eq7_physical_strict_chain {k : ℕ} (p : Fin k → ℝ) (a b : Fin k) (hab : a ≠ b)
    (hq : 0 < p b) (hp : p b < p a) (ε : ℝ) (hε : 0 < ε) :
    ∃ (N : ℕ) (R : ℕ → ProjectiveOutcome k), 0 < N ∧
      R 0 = schmidtEndpoint b ∧ R N = schmidtEndpoint a ∧
      (∀ j ≤ N, 0 < schmidtMass p (R j).ray) ∧
      (∑ j ∈ Finset.range N, (R j).cost p (R (j+1))) < ε := by
  classical
  obtain ⟨N,v,hc⟩ := eq7_strict_exact_endpoint_cost (p a) (p b) ε hq hp hε
  let r (j : ℕ) : ProjectiveOutcome k :=
    if j = 0 then schmidtEndpoint b else
      if j = N+2 then schmidtEndpoint a else strictChartOutcome a b hab (v (j-1))
  have p₀ : 0 ≤ p a := (hq.trans hp).le
  have r0 : r 0 = schmidtEndpoint b := by simp [r]
  have rN : r (N+2) = schmidtEndpoint a := by simp [r]
  have rj (j : ℕ) (hj : j ≤ N) :
    r (j+1) = strictChartOutcome a b hab (v j) := by
    have hne : j+1 ≠ N+2 := by omega
    simp [r,hne,show j ≠ N+1 by omega]
  refine ⟨N+2,r,by omega,r0,rN,?_,?_⟩
  · intro j hj
    have endmass (u : Fin k) : schmidtMass p (schmidtEndpoint u).ray = p u := by
      unfold schmidtMass
      rw [Finset.sum_eq_single u]
      · simp [schmidtEndpoint,ProjectiveOutcome.ray,computationalBasis,unitCoord]
      · intro x _ hx
        simp [schmidtEndpoint,ProjectiveOutcome.ray,computationalBasis,unitCoord,hx]
      · simp
    by_cases h0 : j=0
    · rw [h0,r0,endmass]
      exact hq
    · by_cases ht : j=N+2
      · rw [ht,rN,endmass]
        exact hq.trans hp
      · have hJ : j-1 ≤ N := by omega
        have hjj : j-1+1 = j := by omega
        rw [← hjj,rj _ hJ]
        exact strictChartOutcome_mass_pos p a b hab p₀ hq _
  have start : (r 0).cost p (r 1) = chartCost (p a) (p b) 0 (v 0) := by
    rw [r0, show (1:ℕ)=0+1 by rfl,rj 0 (Nat.zero_le N)]
    change schmidtCost p (unitCoord b) (chartPhysicalBasis a b hab (v 0)) a = _
    rw [← chartRay_zero_embed a b hab,schmidtCost_chart p a b hab p₀ hq]
  have mid (j : ℕ) (hj : j < N) :
      (r (j+1)).cost p (r (j+1+1)) = chartCost (p a) (p b) (v j) (v (j+1)) := by
    rw [rj j (Nat.le_of_lt hj),rj (j+1) hj]
    change schmidtCost p (strictChartOutcome a b hab (v j)).ray
      (chartPhysicalBasis a b hab (v (j+1))) a = _
    rw [strictChartOutcome_ray,schmidtCost_chart p a b hab p₀ hq]
  have last : (r (N+1)).cost p (r (N+1+1)) = (p b)^2 / (p a*‖v N‖^2+p b) := by
    rw [rj N le_rfl,rN]
    change schmidtCost p (strictChartOutcome a b hab (v N)).ray (computationalBasis k) a = _
    rw [strictChartOutcome_ray,schmidtCost_chart_infty p a b hab p₀ hq]
  rw [Finset.sum_range_succ,Finset.sum_range_succ',last,start]
  have H : (∑ j ∈ Finset.range N, (r (j+1)).cost p (r (j+1+1))) =
      ∑ j ∈ Finset.range N, chartCost (p a) (p b) (v j) (v (j+1)) :=
    Finset.sum_congr rfl fun j hj => mid j (Finset.mem_range.mp hj)
  rw [H,add_comm (∑ j ∈ Finset.range N, chartCost (p a) (p b) (v j) (v (j+1)))]
  exact hc

end SingleCopyGisin
#print axioms SingleCopyGisin.eq7_physical_strict_chain
