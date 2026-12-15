module

public import ActualPencilOpen

@[expose] public section

namespace SingleCopyGisin.PairPencil
open scoped BigOperators Matrix
open SingleCopyGisin.QubitOpening

noncomputable def blochRadius (s : Fin 3 → ℝ) : ℝ := Real.sqrt (∑ j, (s j)^2)

theorem blochRadius_pos {s : Fin 3 → ℝ} (hs : s ≠ 0) : 0 < blochRadius s := by
  classical
  obtain ⟨j,hj⟩ : ∃ j, s j ≠ 0 := by
    by_contra! H
    exact hs (funext H)
  exact Real.sqrt_pos.mpr ((sq_pos_of_ne_zero hj).trans_le
    (Finset.single_le_sum (fun j _ => sq_nonneg (s j)) (Finset.mem_univ j)))

noncomputable def lowerBloch (s : Fin 3 → ℝ) : RealBloch :=
  (1/2,fun j => -(s j) / (2*blochRadius s))

theorem lowerBloch_is_light (s : Fin 3 → ℝ) (hs : s ≠ 0) : traceLightCone (lowerBloch s) := by
  have hp := blochRadius_pos hs
  have H : (blochRadius s)^2 = ∑ j, (s j)^2 := Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  unfold traceLightCone
  change (∑ j, (-(s j) / (2*blochRadius s))^2) = (1/2:ℝ)^2
  simp only [div_pow,neg_sq,← Finset.sum_div,← H]
  field_simp [hp.ne']

theorem exact_lower_bloch_projector (s : Fin 3 → ℝ) (hs : s ≠ 0) :
    ∃ u : Fin 2 → ℂ, ∀ i j, hermEntry (blochToHerm (lowerBloch s)) i j = u i * star (u j) :=
  physical_source_of_bloch _ (lowerBloch_is_light s hs) (by norm_num [lowerBloch])

theorem lower_bloch_eigen_relation (r : ℝ) (s : Fin 3 → ℝ) (hs : s ≠ 0) :
    ∀ i j : Fin 2,
      (∑ k : Fin 2, hermEntry (blochToHerm (r,s)) i k * hermEntry (blochToHerm (lowerBloch s)) k j) =
       ((r-blochRadius s : ℝ) : ℂ) * hermEntry (blochToHerm (lowerBloch s)) i j := by
  let t := blochRadius s
  have hT : blochRadius s = t := rfl
  have hp : 0 < t := blochRadius_pos hs
  have ht : t^2 = (s 0)^2 + (s 1)^2 + (s 2)^2 := by
    have H : t^2 = ∑ j, (s j)^2 := Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    simpa [Fin.sum_univ_succ,add_assoc] using H
  have htC : (t:ℂ)^2 = (s 0:ℂ)^2 + (s 1:ℂ)^2 + (s 2:ℂ)^2 := by exact_mod_cast ht
  have hn : (t:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply,Matrix.smul_apply,hermEntry,blochToHerm,lowerBloch,
      Fin.sum_univ_two,smul_eq_mul,hT,star_add,star_mul,star_div₀,Complex.conj_ofReal,
      Complex.star_def,Complex.conj_I] <;>
    push_cast <;>
    field_simp [hn] <;>
    ring_nf <;>
    skip
  all_goals simp only [Complex.I_sq]
  all_goals linear_combination htC

end SingleCopyGisin.PairPencil
#print axioms SingleCopyGisin.PairPencil.lower_bloch_eigen_relation
