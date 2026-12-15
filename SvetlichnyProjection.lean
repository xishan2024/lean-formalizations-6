module

public import SvetlichnyDeviation

@[expose] public section

namespace SingleCopyGisin.Svetlichny
open scoped BigOperators
noncomputable section

variable {R : Type} [Fintype R] {S : R → Vec → Prop} {L : ℝ} {d : ℕ}

theorem spin_raw (u : Fin 2 → ℂ) (i : Fin 3) :
    energy u / 2 * spin u i = transposeDir (raw u) i := by
  by_cases h : energy u / 2 = 0
  · have h₁ : u 0 = 0 := norm_eq_zero.mp (by nlinarith [energy_bound u 0])
    have h₂ : u 1 = 0 := norm_eq_zero.mp (by nlinarith [energy_bound u 1])
    rw [h,zero_mul]
    fin_cases i <;> simp [transposeDir,raw,h₁,h₂]
  · unfold spin
    simp only [Nat.cast_ofNat]
    rw [ite_eq_right h]
    fin_cases i <;> simp [transposeDir,mul_div_cancel₀ _ h]

theorem spin_dist (u v : Fin 2 → ℂ) :
    (energy u/2-energy v/2)^2 + energy u/2 * (energy v/2) * distSq (spin u) (spin v) ≤
      (energy u/2+energy v/2) * gap u v := by
  have h : distSq (transposeDir (raw u)) (transposeDir (raw v)) + (gap u v/2)^2 +
      ((∑ j, star (u j) * v j).im)^2 = (energy u/2+energy v/2)*gap u v := by
    simp [distSq,transposeDir,Fin.sum_univ_three,raw,energy,gap,Fin.sum_univ_two,
      Complex.sq_norm,Complex.normSq_apply]
    ring
  have he : (energy u/2-energy v/2)^2 + energy u/2 * (energy v/2) * distSq (spin u) (spin v) =
      distSq (transposeDir (raw u)) (transposeDir (raw v)) := by
    have hu := spin_unit u
    have hv := spin_unit v
    simp only [dot, Fin.sum_univ_three] at hu hv
    simp only [distSq,Fin.sum_univ_three,← spin_raw]
    linear_combination
      (energy u/2 * (energy v/2) - (energy u/2)^2) * hu +
      (energy u/2 * (energy v/2) - (energy v/2)^2) * hv
  rw [he,← h]
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans (le_add_of_nonneg_right (sq_nonneg _))

theorem Tests.moment_bound (F : Tests S) (hr : F.Regular L) (i : R) (u v : Fin 2 → ℂ) :
    (moment (F.f i) u - moment (F.f i) v)^2 ≤ L * (energy u + energy v) * gap u v := by
  have h := weighted_test (div_nonneg (energy_nonneg u) (by norm_num : (0:ℝ) ≤ 2))
    (div_nonneg (energy_nonneg v) (by norm_num : (0:ℝ) ≤ 2)) (F.nonneg i _ (spin_unit u))
    (F.bound i _ (spin_unit u)) (F.nonneg i _ (spin_unit v)) (F.bound i _ (spin_unit v))
    hr.1 (hr.2 i _ _ (spin_unit u) (spin_unit v))
  have hl : 0 ≤ L := zero_le_one.trans hr.1
  unfold moment
  linarith [mul_le_mul_of_nonneg_left (spin_dist u v) hl]

theorem overlap {A : Type} [Fintype A] (u v : A → ℂ) :
    ‖∑ i, u i*v i‖^2 ≤ energy u * energy v := by
  have h := norm_sum_le Finset.univ (fun i => u i*v i)
  simp only [norm_mul] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq _ (fun i => ‖u i‖) (fun i => ‖v i‖))

theorem projection_gap (V : Encoder (triple d)) (u v : Fin 3 → Ray d) :
    gap (projectRay V u) (projectRay V v) ≤ 2*energy (productRay u - productRay v) := by
  have h (i : Fin 2) :
      ‖projectRay V u i - projectRay V v i‖^2 ≤ energy (productRay u - productRay v) := by
    have hh := overlap (productRay u - productRay v) (fun z => V.row z i)
    rw [show energy (fun z => V.row z i) = 1 from V.norm_col i,mul_one] at hh
    simpa only [projectRay,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib] using hh
  rw [gap,Fin.sum_univ_two,two_mul]
  exact add_le_add (h 0) (h 1)

theorem projection_energy (V : Encoder (triple d)) (u : Fin 3 → Ray d) :
    energy (projectRay V u) ≤ 2 := by
  rw [energy,Fin.sum_univ_two]
  linarith [projectRay_bound V u 0,projectRay_bound V u 1]

theorem Tests.score_bound (F : Tests S) (hr : F.Regular L) (i : R) (V : Encoder (triple d))
    (u v : Fin 3 → Ray d) :
    (score V (F.f i) u - score V (F.f i) v)^2 ≤
      (d : ℝ)^6 * (8*L*energy (productRay u - productRay v)) := by
  have hl : 0 ≤ L := zero_le_one.trans hr.1
  have h := F.moment_bound hr i (projectRay V u) (projectRay V v)
  have he := mul_le_mul_of_nonneg_left (add_le_add (projection_energy V u)
    (projection_energy V v)) hl
  have hn : 0 ≤ gap (projectRay V u) (projectRay V v) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold score
  rw [← mul_sub,mul_pow,← pow_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith [mul_le_mul he (projection_gap V u v) hn (by positivity)]

end
end SingleCopyGisin.Svetlichny
