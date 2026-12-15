module

public import RankEq7Equal

@[expose] public section

namespace SingleCopyGisin
open scoped BigOperators
open HighRank

private theorem chart_equal_cost_bound (q : ℝ) (hq : 0 < q) (u v : ℂ) :
    chartCost q q u v ≤ q * ‖u-v‖^2 := by
  have H : (q : ℂ)*u - (q : ℂ)*v = (q : ℂ)*(u-v) := by ring
  unfold chartCost
  rw [H,norm_mul,Complex.norm_real,Real.norm_of_nonneg hq.le,mul_pow]
  apply (div_le_iff₀ (by positivity)).mpr
  have h₁ : q * ‖u‖^2 + q ≥ q := le_add_of_nonneg_left (by positivity)
  have h₂ : 1 + ‖v‖^2 ≥ 1 := le_add_of_nonneg_right (by positivity)
  have h₃ : q ≤ (q * ‖u‖^2 + q) * (1 + ‖v‖^2) := by
    simpa using (mul_le_mul h₁ h₂ zero_le_one (by positivity))
  nlinarith [mul_le_mul_of_nonneg_left h₃ (show 0 ≤ q * ‖u-v‖^2 by positivity)]

private theorem chart_equal_path (q : ℝ) (hq : 0 < q) (z : ℂ) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∃ v : ℕ → ℂ, 0 < N ∧ v 0 = 0 ∧ v N = z ∧
      ∑ j ∈ Finset.range N, chartCost q q (v j) (v (j+1)) < ε := by
  obtain ⟨N,hN⟩ := exists_nat_gt (max 1 (q * ‖z‖^2 / ε))
  have hNR : 0 < (N : ℝ) := by linarith [le_max_left (1:ℝ) (q * ‖z‖^2 / ε)]
  have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hNR.ne'
  let v (j : ℕ) := ((j : ℂ)/(N : ℂ))*z
  refine ⟨N,v,by exact_mod_cast hNR,by simp [v],by simp [v,hNC],?_⟩
  have Hv (j : ℕ) : v j - v (j+1) = - (z / (N : ℂ)) := by
    dsimp [v]
    push_cast
    field_simp
    ring
  have H (j : ℕ) : chartCost q q (v j) (v (j+1)) ≤ q * (‖z‖ / (N : ℝ))^2 := by
    refine (chart_equal_cost_bound q hq _ _).trans_eq ?_
    rw [Hv,norm_neg,norm_div,Complex.norm_natCast]
  calc
    _ ≤ ∑ _ ∈ Finset.range N, q * (‖z‖ / (N : ℝ))^2 := Finset.sum_le_sum fun j _ => H j
    _ = q * ‖z‖^2 / (N : ℝ) := by simp; field_simp
    _ < ε := by
      apply (div_lt_iff₀ hNR).mpr
      exact (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hN) |>.trans_eq (mul_comm _ _)

theorem chart_complete_path (p q : ℝ) (hq : 0 < q) (h : q ≤ p) (z : ℂ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∃ v : ℕ → ℂ, 0 < N ∧ v 0 = 0 ∧ v N = z ∧
      ∑ j ∈ Finset.range N, chartCost p q (v j) (v (j+1)) < ε := by
  rcases lt_or_eq_of_le h with hp | he
  · obtain ⟨N,v,hend,hstart,hpath⟩ := chart_path_finite_target p q hq hp z ε hε
    let w (j : ℕ) := if j = 0 then 0 else v (j-1)
    refine ⟨N+1,w,by omega,by simp [w],by simpa [w] using hend,?_⟩
    rw [Finset.sum_range_succ']
    have hW (j : ℕ) : w (j+1) = v j := by simp [w]
    simp_rw [hW]
    have hh : ∑ j ∈ Finset.range N, chartCost p q (v j) (v (j+1)) = 0 :=
      Finset.sum_eq_zero fun j hj => hpath j (Finset.mem_range.mp hj)
    rw [hh,zero_add]
    simpa [w] using hstart
  · subst p
    exact chart_equal_path q hq z ε hε

private theorem pair_embed_id (u : Fin 2 → ℂ) : eq7Embed 0 1 u = u := by
  funext j; fin_cases j <;> simp [eq7Embed]

/-- Physical finite chart path; final target may then be retagged in its
own ordered basis whenever the projector is the same. -/
theorem eq7_physical_chart_target (p : Fin 2 → ℝ) (hq : 0 < p 1) (hp : p 1 ≤ p 0)
    (z : ℂ) (ε : ℝ) (hε : 0 < ε) :
    ∃ (N : ℕ) (R : ℕ → ProjectiveOutcome 2), 0 < N ∧
      R 0 = schmidtEndpoint 1 ∧ R N = strictChartOutcome (0 : Fin 2) 1 (by decide) z ∧
      (∀ j ≤ N, 0 < schmidtMass p (R j).ray) ∧
      (∑ j ∈ Finset.range N, (R j).cost p (R (j+1))) < ε := by
  obtain ⟨N,v,hN,hv₀,hvN,hc⟩ := chart_complete_path (p 0) (p 1) hq hp z ε hε
  let r (j : ℕ) := if j=0 then schmidtEndpoint 1 else strictChartOutcome (0 : Fin 2) 1 (by decide) (v j)
  have hr (j : ℕ) : (r j).ray = eq7Embed 0 1 (chartRay (v j)) := by
    by_cases hj : j=0
    · subst j
      rw [hv₀,chartRay_zero_embed (0 : Fin 2) 1 (by decide)]
      rfl
    · rw [show r j = strictChartOutcome (0 : Fin 2) 1 (by decide) (v j) by simp [r,hj]]
      exact strictChartOutcome_ray 0 1 (by decide) _
  refine ⟨N,r,hN,by simp [r],by simp [r,hN.ne',hvN],?_,?_⟩
  · intro j _
    rw [hr,eq7_embed_mass p 0 1 (by decide),chart_mass]
    have hp₀ : 0 ≤ p 0 := hq.le.trans hp
    positivity
  have H (j : ℕ) : (r j).cost p (r (j+1)) = chartCost (p 0) (p 1) (v j) (v (j+1)) := by
    rw [ProjectiveOutcome.cost,hr]
    have ht : r (j+1) = strictChartOutcome (0 : Fin 2) 1 (by decide) (v (j+1)) := by simp [r]
    rw [ht]
    exact schmidtCost_chart p 0 1 (by decide) (hq.le.trans hp) hq _ _
  simpa only [H] using hc
theorem schmidtCost_eq_of_target_phase {k : ℕ} (p : Fin k → ℝ) (u : Fin k → ℂ)
    (V W : Basis k) (a b : Fin k)
    (phase : ℂ) (hphase : ‖phase‖ = 1) (h : ∀ x, V.coef x a = phase * W.coef x b) :
    schmidtCost p u V a = schmidtCost p u W b := by
  classical
  have P (V : Basis k) : (∑ y, ‖ambientDiagInner p (fun x => V.coef x y) u‖^2) =
      ∑ z, ‖(p z : ℂ) * u z‖^2 := by
    let M (y z : Fin k) := star (V.coef z y)
    have hM (z w : Fin k) : (∑ y, star (M y z) * M y w) = if z = w then 1 else 0 := by
      simpa only [M,star_star] using rank_basis_row_inner V z w
    exact rankLeafAmplitude_parseval M (fun z => (p z : ℂ)*u z) hM
  have S (V : Basis k) (j : Fin k) :
      schmidtCost p u V j =
        ((∑ z, ‖(p z : ℂ)*u z‖^2) - ‖ambientDiagInner p (fun x => V.coef x j) u‖^2) /
          schmidtMass p u := by
    unfold schmidtCost
    rw [← Finset.sum_div, ← P V]
    congr 1
    exact (eq_sub_of_add_eq (Finset.sum_erase_add (Finset.univ : Finset (Fin k))
      (fun y => ‖ambientDiagInner p (fun x => V.coef x y) u‖^2) (Finset.mem_univ j)))
  rw [S V a,S W b]
  have H : ambientDiagInner p (fun x => V.coef x a) u =
      star phase * ambientDiagInner p (fun x => W.coef x b) u := by
    unfold ambientDiagInner
    simp_rw [h,star_mul,Finset.mul_sum]
    congr 1; funext j; ring
  rw [H,norm_mul,norm_star,hphase,one_mul]


theorem qubit_ray_phase_chart (U : ProjectiveOutcome 2) (h : U.ray 1 ≠ 0) :
    ∃ z : ℂ, ∃ phase : ℂ, ‖phase‖ = 1 ∧
      ∀ x, U.ray x = phase * (strictChartOutcome (0 : Fin 2) 1 (by decide) z).ray x := by
  let z := U.ray 0 / U.ray 1
  let d := Real.sqrt (1 + ‖z‖^2)
  have hd : 0 < d := by dsimp [d]; positivity
  let phase := U.ray 1 * (d : ℂ)
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hR : ‖U.ray 0‖^2 + ‖U.ray 1‖^2 = 1 := by
    have H := U.1.inner U.2 U.2
    simp only [Fin.sum_univ_two,if_true,eq7_normsq_mul] at H
    exact_mod_cast H
  have hnorm : ‖phase‖ = 1 := by
    dsimp [phase]
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hd.le]
    have H : (‖U.ray 1‖ * d)^2 = 1 := by
      rw [mul_pow]
      have hd'' : d^2 = 1 + ‖z‖^2 := Real.sq_sqrt (by positivity)
      rw [hd'']
      dsimp [z]
      rw [norm_div]
      field_simp [norm_ne_zero_iff.mpr h]
      linarith
    nlinarith [mul_nonneg (norm_nonneg (U.ray 1)) hd.le]
  refine ⟨z,phase,hnorm,?_⟩
  intro x
  rw [strictChartOutcome_ray,pair_embed_id]
  fin_cases x
  · change U.ray 0 = (U.ray 1 * (d : ℂ)) * (z / (d : ℂ))
    dsimp [z]; field_simp
  · change U.ray 1 = (U.ray 1 * (d : ℂ)) * (1 / (d : ℂ))
    field_simp

theorem qubit_ray_phase_infty (U : ProjectiveOutcome 2) (h : U.ray 1 = 0) :
    ∃ phase : ℂ, ‖phase‖ = 1 ∧ ∀ x, U.ray x = phase * (schmidtEndpoint (0 : Fin 2)).ray x := by
  have H := U.1.inner U.2 U.2
  simp only [Fin.sum_univ_two,if_true,eq7_normsq_mul] at H
  have HR : ‖U.ray 0‖^2 + ‖U.ray 1‖^2 = 1 := by exact_mod_cast H
  rw [h,norm_zero] at HR
  refine ⟨U.ray 0,by nlinarith [norm_nonneg (U.ray 0)],?_⟩
  intro x
  fin_cases x
  · simp [schmidtEndpoint,ProjectiveOutcome.ray,computationalBasis,unitCoord]
  · change U.ray 1 = _
    rw [h]; simp [schmidtEndpoint,ProjectiveOutcome.ray,computationalBasis,unitCoord]

theorem positive_qubit_schmidt_mass (p : Fin 2 → ℝ) (hq : 0 < p 1) (hp : p 1 ≤ p 0)
    (U : ProjectiveOutcome 2) : 0 < schmidtMass p U.ray := by
  have H := U.1.inner U.2 U.2
  simp only [Fin.sum_univ_two,if_true,eq7_normsq_mul] at H
  have HR : ‖U.ray 0‖^2 + ‖U.ray 1‖^2 = 1 := by exact_mod_cast H
  unfold schmidtMass
  rw [Fin.sum_univ_two]
  nlinarith [sq_nonneg ‖U.ray 0‖,mul_nonneg (sub_nonneg.mpr hp) (sq_nonneg ‖U.ray 0‖),
    congrArg (fun x : ℝ => (p 1)*x) HR]

/-- Arbitrary endpoint, in its original ordered basis. The last outcome
labels are not changed just to make a chart formula convenient. -/
theorem eq7_physical_arbitrary_target (p : Fin 2 → ℝ) (hq : 0 < p 1) (hp : p 1 ≤ p 0)
    (U : ProjectiveOutcome 2) (ε : ℝ) (hε : 0 < ε) :
    ∃ (N : ℕ) (R : ℕ → ProjectiveOutcome 2), 0 < N ∧
      R 0 = schmidtEndpoint 1 ∧ R N = U ∧
      (∀ j ≤ N, 0 < schmidtMass p (R j).ray) ∧
      (∑ j ∈ Finset.range N, (R j).cost p (R (j+1))) < ε := by
  have aux (V : ProjectiveOutcome 2) (hV : ∃ (N : ℕ) (R : ℕ → ProjectiveOutcome 2),
      0 < N ∧ R 0 = schmidtEndpoint 1 ∧ R N = V ∧
      (∀ j ≤ N, 0 < schmidtMass p (R j).ray) ∧
      (∑ j ∈ Finset.range N, (R j).cost p (R (j+1))) < ε)
      (phase : ℂ) (hphase : ‖phase‖ = 1) (hUV : ∀ x, U.ray x = phase * V.ray x) :
      ∃ (N : ℕ) (R : ℕ → ProjectiveOutcome 2), 0 < N ∧
        R 0 = schmidtEndpoint 1 ∧ R N = U ∧
        (∀ j ≤ N, 0 < schmidtMass p (R j).ray) ∧
        (∑ j ∈ Finset.range N, (R j).cost p (R (j+1))) < ε := by
    obtain ⟨N,R,hN,hR₀,hRN,_,hc⟩ := hV
    let S (j : ℕ) := if j=N then U else R j
    refine ⟨N,S,hN,by simpa [S,hN.ne'.symm] using hR₀,by simp [S],
      (fun j _ => positive_qubit_schmidt_mass p hq hp (S j)),?_⟩
    have hS : (∑ j ∈ Finset.range N, (S j).cost p (S (j+1))) =
        ∑ j ∈ Finset.range N, (R j).cost p (R (j+1)) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj' : j < N := Finset.mem_range.mp hj
      by_cases H : j+1=N
      · simp only [S,if_neg hj'.ne,if_pos H,ProjectiveOutcome.cost]
        rw [H,hRN]
        exact schmidtCost_eq_of_target_phase _ _ _ _ _ _ phase hphase hUV
      · simp [S,hj'.ne,H]
    rw [hS]
    exact hc
  by_cases h : U.ray 1 = 0
  · obtain ⟨phase,hphase,hU⟩ := qubit_ray_phase_infty U h
    exact aux _ (eq7_physical_chain p 0 1 (by decide) hq hp ε hε) phase hphase hU
  · obtain ⟨z,phase,hphase,hU⟩ := qubit_ray_phase_chart U h
    exact aux _ (eq7_physical_chart_target p hq hp z ε hε) phase hphase hU
end SingleCopyGisin

#print axioms SingleCopyGisin.eq7_physical_arbitrary_target
