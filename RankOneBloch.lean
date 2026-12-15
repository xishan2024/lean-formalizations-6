module

public import SourceCoordinatesWake
public import Mathlib.Data.Real.Sqrt

@[expose] public section

open scoped Matrix
namespace SingleCopyGisin.PairPencil

/-- A trace-positive determinant-zero source point is an actual pure
projecting bra up to its trace; this includes either zero diagonal pivot. -/
theorem positive_rank_one_factor (a d : ℝ) (z : ℂ)
    (hdet : a*d = Complex.normSq z) (htr : 0 < a+d) :
    ∃ u : Fin 2 → ℂ, ∀ i j, hermEntry (a,d,z) i j = u i * star (u j) := by
  classical
  have hprod : 0 ≤ a*d := hdet ▸ Complex.normSq_nonneg z
  by_cases ha : 0 < a
  · let r : ℝ := Real.sqrt a
    have hr : 0 < r := Real.sqrt_pos.2 ha
    have hsq : r*r = a := Real.mul_self_sqrt ha.le
    have hrc : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    let u : Fin 2 → ℂ := fun i => if i = 0 then (r:ℂ) else star z/(r:ℂ)
    refine ⟨u, ?_⟩
    intro i j
    have hA : (r:ℂ)*(r:ℂ) = (a:ℂ) := by exact_mod_cast hsq
    have hD : (a:ℂ)*(d:ℂ) = star z*z := by
      rw [Complex.star_def, mul_comm ((starRingEnd ℂ) z) z, Complex.mul_conj]
      exact_mod_cast hdet
    fin_cases i <;> fin_cases j <;>
      norm_num [hermEntry,u,star_div,star_star,Complex.star_def,Complex.conj_ofReal] 
    · exact hA.symm
    · field_simp
    · field_simp
    · field_simp
      rw [pow_two,hA,mul_comm (d:ℂ) (a:ℂ),hD]
      rfl
  · have ha0 : a = 0 := by
      by_cases hn : a = 0
      · exact hn
      · have hneg : a < 0 := lt_of_le_of_ne (le_of_not_gt ha) hn
        have hd : 0 < d := by linarith
        exact ((not_lt_of_ge hprod) (mul_neg_of_neg_of_pos hneg hd)).elim
    subst a
    have hz : z = 0 := Complex.normSq_eq_zero.mp (by simpa using hdet.symm)
    subst z
    have hd : 0 < d := by simpa using htr
    let u : Fin 2 → ℂ := fun i => if i = 0 then 0 else (Real.sqrt d:ℂ)
    refine ⟨u, ?_⟩
    intro i j
    have hD : (Real.sqrt d:ℂ)*(Real.sqrt d:ℂ) = (d:ℂ) := by
      exact_mod_cast Real.mul_self_sqrt hd.le
    fin_cases i <;> fin_cases j <;>
      norm_num [hermEntry,u,Complex.star_def,Complex.conj_ofReal, hD]

#print axioms positive_rank_one_factor
end SingleCopyGisin.PairPencil
