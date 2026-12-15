module

public import RankEq7Cost

@[expose] public section

namespace SingleCopyGisin
open scoped BigOperators
open HighRank

noncomputable def eq7Perp (u : Fin 2 → ℂ) : Fin 2 → ℂ := ![star (u 1), -(star (u 0))]

noncomputable def eq7UnitBasis (u : Fin 2 → ℂ) (h : ‖u 0‖^2 + ‖u 1‖^2 = 1) : Basis 2 where
  coef x a := if a = 0 then u x else eq7Perp u x
  inner a b := by
    have H : star (u 0)*u 0 + star (u 1)*u 1 = 1 := by
      rw [eq7_normsq_mul,eq7_normsq_mul,← Complex.ofReal_add,h,Complex.ofReal_one]
    fin_cases a <;> fin_cases b <;>
      simp [Fin.sum_univ_two,eq7Perp,star_neg,star_star,H] <;>
      first | simpa only [starRingEnd_apply,mul_comm,add_comm] using H | ring

@[simp] theorem eq7UnitBasis_ray (u : Fin 2 → ℂ) (h : ‖u 0‖^2 + ‖u 1‖^2 = 1) :
    (fun x => (eq7UnitBasis u h).coef x 0) = u := by funext x; simp [eq7UnitBasis]

@[simp] theorem eq7UnitBasis_perp (u : Fin 2 → ℂ) (h : ‖u 0‖^2 + ‖u 1‖^2 = 1) :
    (fun x => (eq7UnitBasis u h).coef x 1) = eq7Perp u := by funext x; simp [eq7UnitBasis]

theorem chartRay_norm (z : ℂ) : ‖chartRay z 0‖^2+‖chartRay z 1‖^2 = 1 := by
  have h : 1 + ‖z‖^2 ≠ 0 := (by positivity : 0 < 1 + ‖z‖^2).ne'
  have H := chart_mass 1 1 z
  simp only [one_mul] at H
  rw [add_comm (‖z‖^2) 1,div_self h] at H
  exact H

theorem eq7Perp_chartRay (z : ℂ) : eq7Perp (chartRay z) = chartPerp z := by
  funext i
  fin_cases i <;>
    simp [eq7Perp,chartRay,chartPerp,star_div₀,Complex.conj_ofReal,neg_div]

noncomputable def chartPhysicalBasis {k : ℕ} (a b : Fin k) (hab : a ≠ b) (z : ℂ) : Basis k :=
  pairBasis a b hab (eq7UnitBasis (chartRay z) (chartRay_norm z))

theorem chartPhysicalBasis_ray {k : ℕ} (a b : Fin k) (hab : a ≠ b) (z : ℂ) :
    (fun x => (chartPhysicalBasis a b hab z).coef x a) = eq7Embed a b (chartRay z) := by
  rw [chartPhysicalBasis,pairBasis_col_a,eq7UnitBasis_ray]

theorem chartRay_zero_embed {k : ℕ} (a b : Fin k) (hab : a ≠ b) :
    eq7Embed a b (chartRay 0) = unitCoord b := by
  funext i
  by_cases ha : i = a
  · subst i; simp [chartRay,unitCoord,hab]
  · by_cases hb : i = b <;> simp [eq7Embed,unitCoord,chartRay,ha,hb,hab.symm]

theorem schmidtCost_chart {k : ℕ} (p : Fin k → ℝ) (a b : Fin k) (hab : a ≠ b)
    (hp : 0 ≤ p a) (hq : 0 < p b) (z v : ℂ) :
    schmidtCost p (eq7Embed a b (chartRay z)) (chartPhysicalBasis a b hab v) a =
      chartCost (p a) (p b) z v := by
  rw [chartPhysicalBasis,schmidtCost_pair]
  simp only [congrFun (eq7UnitBasis_perp _ _) 0, congrFun (eq7UnitBasis_perp _ _) 1, eq7Perp_chartRay]
  exact chart_cost_of_measurement _ _ _ _ hp hq

theorem schmidtCost_chart_infty {k : ℕ} (p : Fin k → ℝ) (a b : Fin k) (hab : a ≠ b)
    (hp : 0 ≤ p a) (hq : 0 < p b) (z : ℂ) :
    schmidtCost p (eq7Embed a b (chartRay z)) (computationalBasis k) a =
      (p b)^2 / (p a*‖z‖^2+p b) := by
  rw [schmidtCost_computational p a b hab]
  exact chart_cost_to_infinity _ _ _ hp hq

end SingleCopyGisin
#print axioms SingleCopyGisin.schmidtCost_chart
#print axioms SingleCopyGisin.schmidtCost_chart_infty
