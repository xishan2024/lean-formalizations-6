module

public import PrivateHaarQRTransport
public import PrivateHaarSquareChernoff

@[expose] public section

namespace SingleCopyGisin.Svetlichny.PrivateHaar
open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "V" => EuclideanSpace ℂ n
noncomputable local instance : InnerProductSpace ℝ V := InnerProductSpace.rclikeToReal ℂ V

noncomputable def qrCardGood (n : Type*) [Fintype n] :
    Set (EuclideanSpace ℂ n × EuclideanSpace ℂ n) :=
  gaussianQRGood (Real.sqrt ((↑(2 * Fintype.card n) : ℝ)/4))
    (Real.sqrt ((↑(2 * (Fintype.card n - 1)) : ℝ)/4))
    (Real.sqrt (4*(↑(2 * Fintype.card n) : ℝ)))

noncomputable def qrBadBound (N : ℕ) : ENNReal :=
  ENNReal.ofReal ((4/5 : ℝ)^(2*N)) + ENNReal.ofReal ((3/4 : ℝ)^(2*N)) +
    ENNReal.ofReal ((4/5 : ℝ)^(2*(N-1)))

theorem qrCardGood_measurable : MeasurableSet (qrCardGood n) := gaussianQRGood_measurable _ _ _

theorem qrCardGood_badBound :
    unitaryGaussianPair (qrCardGood n)ᶜ ≤ qrBadBound (Fintype.card n) := by
  have h := standardComplexGaussian_qr_bad_norm_pair (E:=V)
  dsimp only at h
  rw [show Module.finrank ℂ V = Fintype.card n by simp] at h
  apply (measure_mono (μ:=unitaryGaussianPair) ?_).trans h
  intro p hp
  let N : ℝ := (↑(2*Fintype.card n) : ℝ)
  let K : ℝ := (↑(2*(Fintype.card n-1)) : ℝ)
  have hn : 0 ≤ N := by dsimp [N]; positivity
  have hk : 0 ≤ K := by dsimp [K]; positivity
  have hA := Real.sq_sqrt (show 0 ≤ N/4 by positivity)
  have hB := Real.sq_sqrt (show 0 ≤ K/4 by positivity)
  have hC := Real.sq_sqrt (show 0 ≤ 4*N by positivity)
  by_cases h₁ : ‖p.1‖^2 ≤ N/4
  · exact Or.inl (Or.inl h₁)
  by_cases h₂ : 4*N ≤ ‖p.2‖^2
  · exact Or.inl (Or.inr h₂)
  have hx : p.1 ≠ 0 := by
    intro hx
    exact h₁ (by simpa [hx] using div_nonneg hn (by norm_num : (0:ℝ) ≤ 4))
  refine Or.inr ⟨hx,?_⟩
  change ‖qrResidue (qrNormalize p.1) p.2‖^2 ≤ K/4
  by_contra! h₃
  apply hp
  change Real.sqrt (N/4) ≤ ‖p.1‖ ∧ ‖p.2‖ ≤ Real.sqrt (4*N) ∧
    Real.sqrt (K/4) ≤ ‖qrResidue (qrNormalize p.1) p.2‖
  refine ⟨le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) (by rw [hA]; exact (lt_of_not_ge h₁).le),
    le_of_pow_le_pow_left₀ two_ne_zero (Real.sqrt_nonneg _) (by rw [hC]; exact (lt_of_not_ge h₂).le),
    le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) (by rw [hB]; exact h₃.le)⟩

#print axioms qrCardGood_badBound

section Numeric
variable {N : ℕ}
noncomputable def qrRadiusA (N : ℕ) := Real.sqrt ((↑(2*N) : ℝ)/4)
noncomputable def qrRadiusB (N : ℕ) := Real.sqrt ((↑(2*(N-1)) : ℝ)/4)
noncomputable def qrRadiusT (N : ℕ) := Real.sqrt (4*(↑(2*N) : ℝ))

theorem qrCardGood_eq : qrCardGood n = gaussianQRGood
    (qrRadiusA (Fintype.card n)) (qrRadiusB (Fintype.card n)) (qrRadiusT (Fintype.card n)) := rfl

theorem qrRadii_bounds (hN : 2 ≤ N) :
    Real.sqrt N / 2 ≤ qrRadiusA N ∧
    Real.sqrt N / 2 ≤ qrRadiusB N ∧ qrRadiusT N ≤ 3 * Real.sqrt N := by
  have hN' : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hn : 0 < (N:ℝ) := by linarith
  have ht : (↑(N-1) : ℝ) = (N:ℝ)-1 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have hs := Real.sq_sqrt hn.le
  have hA : (qrRadiusA N)^2 = (N:ℝ)/2 := by
    unfold qrRadiusA
    rw [Real.sq_sqrt (by positivity)]
    push_cast
    ring
  have hB : (qrRadiusB N)^2 = ((N:ℝ)-1)/2 := by
    unfold qrRadiusB
    rw [Real.sq_sqrt (by positivity), Nat.cast_mul, ht]
    norm_num
    ring
  have hT : (qrRadiusT N)^2 = 8*(N:ℝ) := by
    unfold qrRadiusT
    rw [Real.sq_sqrt (by positivity)]
    push_cast
    ring
  refine ⟨le_of_pow_le_pow_left₀ two_ne_zero (Real.sqrt_nonneg _)
      (by rw [div_pow, hs, hA]; norm_num; linarith),
    le_of_pow_le_pow_left₀ two_ne_zero (Real.sqrt_nonneg _)
      (by rw [div_pow, hs, hB]; norm_num; linarith),
    le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
      (by rw [mul_pow, hs, hT]; norm_num; linarith)⟩

#print axioms qrRadii_bounds
end Numeric


section Limits
open Filter
open scoped Topology

theorem tendsto_qrBadBound : Tendsto qrBadBound atTop (𝓝 0) := by
  have ha : Tendsto (fun N : ℕ => ((4/5:ℝ)^2)^N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hb : Tendsto (fun N : ℕ => ((3/4:ℝ)^2)^N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have ht : Tendsto (fun N : ℕ => N-1) atTop atTop := by
    apply tendsto_atTop.2
    intro m
    filter_upwards [eventually_ge_atTop (m+1)] with N hN
    omega
  have hc := ha.comp ht
  have h := ((ENNReal.continuous_ofReal.continuousAt.tendsto.comp ha).add
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hb)).add
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hc)
  change Tendsto (fun N => ENNReal.ofReal ((4/5:ℝ)^(2*N)) +
    ENNReal.ofReal ((3/4:ℝ)^(2*N)) + ENNReal.ofReal ((4/5:ℝ)^(2*(N-1)))) atTop (𝓝 0)
  simpa [pow_mul, Function.comp_def] using h

theorem qrBadBound_eventually_small {r : ℝ} (hr : 0 < r) :
    ∀ᶠ N : ℕ in atTop, qrBadBound N ≤ ENNReal.ofReal (min (1/2) (r/32)) := by
  have ht : 0 < ENNReal.ofReal (min (1/2) (r/32)) := by
    exact ENNReal.ofReal_pos.mpr (lt_min (by norm_num) (by positivity))
  exact (tendsto_qrBadBound.eventually (gt_mem_nhds ht)).mono (fun _ hn => hn.le)

#print axioms qrBadBound_eventually_small
end Limits

end SingleCopyGisin.Svetlichny.PrivateHaar

