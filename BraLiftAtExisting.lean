module

public import BlochRayTarget

@[expose] public section

namespace SingleCopyGisin.PairPencil
open Matrix SingleCopyGisin.QubitOpening Filter
open scoped Matrix BigOperators

theorem braLiftExistsAt (u : Fin 2 → ℂ) (hu : u 0 ≠ 0) :
    0 < (braBloch u).1+(braBloch u).2 2 ∧
    ∃ q : ℂ, q*star q=1 ∧ braLiftZero q (braBloch u)=u := by
  let z := braBloch u
  let A : ℂ := (Real.sqrt (z.1+z.2 2) : ℝ)
  let c : ℂ := (z.2 0:ℂ)+(z.2 1:ℂ)*Complex.I
  have E i j := congrFun (congrFun (braEntries u) i) j
  have H0 : ((z.1+z.2 2:ℝ):ℂ) = u 0 * star (u 0) := by
    simpa [z,hermEntry,blochToHerm,braOuter] using E 0 0
  have H1 : c = u 0*star (u 1) := by
    simpa [c,z,hermEntry,blochToHerm,braOuter] using E 0 1
  have HN : (z.1+z.2 2) = Complex.normSq (u 0) := by
    apply Complex.ofReal_injective
    rw [H0]
    exact Complex.mul_conj _
  have hp : 0 < z.1+z.2 2 := HN.symm ▸ Complex.normSq_pos.mpr hu
  have hA : A ≠ 0 := by dsimp [A]; exact_mod_cast (Real.sqrt_pos.mpr hp).ne'
  have hAstar : star A = A := by simp [A,Complex.star_def]
  have hAsq : A*A = u 0*star (u 0) := by
    rw [← H0]
    dsimp [A]
    exact_mod_cast Real.mul_self_sqrt hp.le
  let q := u 0/A
  refine ⟨hp,q,?_,?_⟩
  · change (u 0/A)*star (u 0/A)=1
    rw [star_div₀,hAstar,div_mul_div_comm,hAsq,div_self (mul_ne_zero hu (star_ne_zero.mpr hu))]
  · funext j
    fin_cases j
    · change (u 0/A)*A = u 0
      exact div_mul_cancel₀ _ hA
    · change (u 0/A)*(star c/A)=u 1
      rw [H1,StarMul.star_mul,star_star,div_mul_div_comm,hAsq]
      field_simp [hu,star_ne_zero.mpr hu]

theorem lowerBloch_trace (s : Fin 3 → ℝ) : (lowerBloch s).1=1/2 := rfl

theorem targetBloch_at_projector (s : Fin 3 → ℝ) (hs : s ≠ 0)
    (u : Fin 2 → ℂ) (h : braOuter u = hermEntry (blochToHerm (lowerBloch s))) :
    u ≠ 0 ∧ targetBlochVector (blochRadius s) u = s := by
  have Z : braBloch u = lowerBloch s := by
    unfold braBloch
    rw [h]
    exact hermToBloch_blochToHerm _
  have hU : u ≠ 0 := by
    intro e
    have H := congrArg Prod.fst Z
    rw [lowerBloch_trace,braBloch_trace,e] at H
    norm_num at H
  refine ⟨hU,?_⟩
  funext j
  change -(blochRadius s*((braBloch u).2 j/(braBloch u).1))=s j
  rw [Z]
  change -(blochRadius s*((-(s j)/(2*blochRadius s))/(1/2)))=s j
  field_simp [(blochRadius_pos hs).ne']
  <;> ring

end SingleCopyGisin.PairPencil
#print axioms SingleCopyGisin.PairPencil.braLiftExistsAt
#print axioms SingleCopyGisin.PairPencil.targetBloch_at_projector
