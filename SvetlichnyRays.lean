module

public import SvetlichnyBlocks

@[expose] public section

namespace SingleCopyGisin.Svetlichny
open scoped BigOperators
noncomputable section

variable {A Z : Type} [Fintype A] [Fintype Z] {d : ℕ}

def energy (u : Z → ℂ) := ∑ z, ‖u z‖^2

theorem energy_nonneg (u : Z → ℂ) : 0 ≤ energy u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem energy_bound (u : Z → ℂ) (z : Z) : ‖u z‖^2 ≤ energy u :=
  Finset.single_le_sum (f := fun i => ‖u i‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ z)

theorem energy_scale (r : ℝ) (u : Z → ℂ) :
    energy (fun z => (r : ℂ) * u z) = r^2 * energy u := by
  simp [energy,mul_pow,Complex.norm_real,Real.norm_eq_abs,Finset.mul_sum]

abbrev Ray (d : ℕ) := {u : Fin d → ℂ // energy u = 1}

variable [NeZero d]

def ray (u : Fin d → ℂ) : Ray d :=
  if h : energy u = 0 then
    ⟨fun i => if i = 0 then 1 else 0,by simp [energy,apply_ite (fun z : ℂ => ‖z‖^2)]⟩
  else
    ⟨fun i => ((Real.sqrt (energy u))⁻¹ : ℝ) * u i,by
      rw [energy_scale,inv_pow,Real.sq_sqrt (energy_nonneg _),inv_mul_cancel₀ h]⟩

theorem recover (u : Fin d → ℂ) (i : Fin d) :
    (Real.sqrt (energy u) : ℂ) * (ray u).val i = u i := by
  unfold ray
  by_cases h : energy u = 0
  · rw [dite_eq_left h]
    have hi := energy_bound u i
    have hz : ‖u i‖ = 0 := by nlinarith
    simp [h,norm_eq_zero.mp hz]
  · rw [dite_eq_right h]
    have hs : (Real.sqrt (energy u) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 (lt_of_le_of_ne (energy_nonneg u) (Ne.symm h))).ne'
    simp only [Complex.ofReal_inv,← mul_assoc,mul_inv_cancel₀ hs,one_mul]

structure Distribution (A : Type) [Fintype A] where
  p : A → ℝ
  nonneg : ∀ a, 0 ≤ p a
  total : ∑ a, p a = 1

namespace Frame

def sampling (M : Frame (Fin d) A) : Distribution A where
  p a := energy (M.row a) / d
  nonneg a := div_nonneg (energy_nonneg _) (by positivity)
  total := by
    unfold energy
    rw [← Finset.sum_div,Finset.sum_comm]
    simp [M.norm_col,NeZero.ne d]

theorem isotropic (M : Frame (Fin d) A) (i j : Fin d) :
    ∑ a, (M.sampling.p a : ℂ) * (star ((ray (M.row a)).val i) * (ray (M.row a)).val j) =
      (if i = j then 1 else 0) / (d : ℂ) := by
  rw [← M.complete,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a _
  let u := M.row a
  have h : ((energy u : ℝ) : ℂ) = (Real.sqrt (energy u) : ℂ)^2 := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (energy_nonneg _)]
  change (↑(energy u / d) : ℂ) * (star ((ray u).val i) * (ray u).val j) = star (u i) * u j / d
  rw [Complex.ofReal_div,Complex.ofReal_natCast,h]
  conv_rhs => rw [← recover u i,← recover u j,star_mul,Complex.star_def,Complex.conj_ofReal]
  simp only [Complex.star_def]
  ring

end Frame

def spin (u : Fin 2 → ℂ) : Vec :=
  transposeDir (if energy u / ((2:ℕ) : ℝ) = 0 then ![0,0,1] else fun i => raw u i / (energy u / ((2:ℕ) : ℝ)))

theorem spin_unit (u : Fin 2 → ℂ) : dot (spin u) (spin u) = 1 := by
  have he : dot (raw u) (raw u) = (energy u / 2)^2 := by
    simp [dot, Fin.sum_univ_three,raw,energy,Fin.sum_univ_two,Complex.sq_norm,Complex.normSq_apply]
    ring
  unfold spin
  simp only [Nat.cast_ofNat]
  split
  · simp [dot,Fin.sum_univ_three,transposeDir]
  · rename_i h
    have h' : dot (fun i => raw u i / (energy u / 2)) (fun i => raw u i / (energy u / 2)) = 1 := by
      simp only [dot,div_mul_div_comm]
      rw [← Finset.sum_div,← div_mul_div_comm, ← pow_two (energy u / 2),div_eq_iff (pow_ne_zero 2 h),one_mul]
      exact he
    simpa [dot,Fin.sum_univ_three,transposeDir] using h'

def moment (f : Vec → ℝ) (u : Fin 2 → ℂ) := energy u / ((2:ℕ) : ℝ) * f (spin u)

theorem moment_scale (f : Vec → ℝ) (r : ℝ) (u : Fin 2 → ℂ) :
    moment f (fun i => (r : ℂ)*u i) = r^2 * moment f u := by
  have he (i) : raw (fun j => (r : ℂ)*u j) i = r^2*raw u i := by
    fin_cases i <;> simp [raw,Complex.norm_real,Real.norm_eq_abs,mul_pow] <;> ring
  by_cases h : energy u = 0
  · simp [moment,energy_scale,h]
  by_cases hr : r = 0
  · simp [moment,energy,hr]
  have hs : spin (fun i => (r : ℂ)*u i) = spin u := by
    unfold spin
    simp only [Nat.cast_ofNat]
    rw [energy_scale,ite_eq_right (by positivity : r^2 * energy u / 2 ≠ 0),ite_eq_right (by positivity : energy u / 2 ≠ 0)]
    congr 1
    funext i
    rw [he]
    field_simp
  rw [moment,energy_scale,hs,moment]
  ring

end
end SingleCopyGisin.Svetlichny
