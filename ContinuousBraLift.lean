module

public import PhysicalJointOpen
public import BlochLowerEig

@[expose] public section

namespace SingleCopyGisin.PairPencil
open scoped Matrix BigOperators
open Matrix SingleCopyGisin.QubitOpening Filter

noncomputable def braOuter (u : Fin 2 → ℂ) : Mat2 := fun i j => u i*star (u j)
noncomputable def braBloch (u : Fin 2 → ℂ) : RealBloch := matrixToBloch (braOuter u)
noncomputable def braLiftZero (q : ℂ) (z : RealBloch) (i : Fin 2) : ℂ :=
  let a : ℂ := (Real.sqrt (z.1+z.2 2) : ℝ)
  q * if i=0 then a else star ((z.2 0:ℂ)+(z.2 1:ℂ)*Complex.I)/a

theorem braOuter_hermitian (u : Fin 2 → ℂ) : (braOuter u)ᴴ = braOuter u := by
  ext i j
  simp [braOuter,Matrix.conjTranspose_apply,StarMul.star_mul,mul_comm]

theorem braEntries (u : Fin 2 → ℂ) :
    (hermEntry (blochToHerm (braBloch u)) : Mat2) = braOuter u :=
  hermEntry_of_matrixToBloch _ (braOuter_hermitian u)

theorem braLiftZero_continuousAt (q : ℂ) (z : RealBloch) (hz : 0 < z.1+z.2 2) :
    ContinuousAt (braLiftZero q) z := by
  apply continuousAt_pi.mpr
  intro i
  have ha : Continuous (fun z : RealBloch => (Real.sqrt (z.1+z.2 2) : ℝ)) :=
    Real.continuous_sqrt.comp (continuous_fst.add ((continuous_apply 2).comp continuous_snd))
  have ha' : Continuous (fun z : RealBloch => (Real.sqrt (z.1+z.2 2) : ℂ)) :=
    Complex.continuous_ofReal.comp ha
  have hne : (Real.sqrt (z.1+z.2 2) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hz).ne'
  let b (z : RealBloch) := (z.2 0:ℂ)+(z.2 1:ℂ)*Complex.I
  have hb : Continuous b :=
    (Complex.continuous_ofReal.comp ((continuous_apply 0).comp continuous_snd)).add
      ((Complex.continuous_ofReal.comp ((continuous_apply 1).comp continuous_snd)).mul continuous_const)
  fin_cases i
  · simpa [braLiftZero] using! continuousAt_const.mul (ha'.continuousAt (x:=z))
  · have C : ContinuousAt (fun x : RealBloch => star (b x)) z := continuous_star.continuousAt.comp hb.continuousAt
    simpa [braLiftZero,b] using! continuousAt_const.mul (C.div ha'.continuousAt hne)

theorem braLiftZero_recovers (z : RealBloch) (hz : 0 < z.1+z.2 2)
    (cone : traceLightCone z) (q : ℂ) (hq : q*star q=1) :
    braOuter (braLiftZero q z) = hermEntry (blochToHerm z) := by
  let a := z.1 + z.2 2
  let d := z.1 - z.2 2
  let c : ℂ := (z.2 0:ℂ)+(z.2 1:ℂ)*Complex.I
  let A : ℂ := (Real.sqrt a : ℝ)
  have hAN : A ≠ 0 := by dsimp [A,a]; exact_mod_cast (Real.sqrt_pos.mpr hz).ne'
  have hAA : A*A = (a:ℂ) := by dsimp [A]; exact_mod_cast (Real.mul_self_sqrt hz.le)
  have hAS : star A = A := by simp [A,Complex.star_def]
  have HC : c*star c = (a*d:ℝ) := by
    rw [Complex.star_def,Complex.mul_conj]
    exact_mod_cast ((bloch_rank_one_det z).2 cone).symm
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.of_apply,braOuter,braLiftZero,blochToHerm,hermEntry,
      Fin.zero_eta,Fin.mk_one,zero_ne_one,one_ne_zero,if_pos,if_neg,if_false,
      StarMul.star_mul,star_div₀,star_star] <;>
    change _ = _
  · change q*A*(star A*star q) = (a:ℂ)
    rw [hAS,show q*A*(A*star q) = (q*star q)*(A*A) by ring,hq,one_mul,hAA]
  · change q*A*((c/star A)*star q) = c
    rw [hAS]
    calc
      _ = (q*star q)*(A/A)*c := by simp only [div_eq_mul_inv]; ring
      _ = _ := by rw [hq,div_self hAN,one_mul,one_mul]
  · change q*(star c/A)*(star A*star q) = star c
    rw [hAS]
    calc
      _ = (q*star q)*(A/A)*star c := by simp only [div_eq_mul_inv]; ring
      _ = _ := by rw [hq,div_self hAN,one_mul,one_mul]
  · change q*(star c/A)*((c/star A)*star q) = (d:ℂ)
    rw [hAS]
    have Hmul : (star c*c) = (A*A)*(d:ℂ) := by
      rw [mul_comm (star c),HC,Complex.ofReal_mul,hAA]
    calc
      _ = (q*star q)*((star c*c)/(A*A)) := by simp only [div_eq_mul_inv,_root_.mul_inv_rev]; ring
      _ = _ := by rw [hq,Hmul,one_mul,mul_comm (A*A),mul_div_cancel_right₀ _ (mul_ne_zero hAN hAN)]

end SingleCopyGisin.PairPencil
#print axioms SingleCopyGisin.PairPencil.braLiftZero_recovers
