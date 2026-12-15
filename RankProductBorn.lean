module

public import RankBornTotal
public import Coarsening

@[expose] public section

namespace SingleCopyGisin
open scoped BigOperators

variable {I : Type} [Fintype I] [DecidableEq I]
variable {d : I → ℕ}

abbrev FamilyWord (d : I → ℕ) := Config (fun j => Fin (d j))

noncomputable def familyAmplitude (ψ : FamilyWord d → ℂ)
    (U : ∀ j, Basis (d j)) (a : FamilyWord d) : ℂ :=
  ∑ z, (∏ j, star ((U j).coef (z j) (a j))) * ψ z

noncomputable def familyEnergy (ψ : FamilyWord d → ℂ) : ℝ :=
  ∑ z, ‖ψ z‖^2

noncomputable def familyBorn (ψ : FamilyWord d → ℂ)
    (U : ∀ j, Basis (d j)) (a : FamilyWord d) : ℝ :=
  ‖familyAmplitude ψ U a‖^2

theorem familyParseval (ψ : FamilyWord d → ℂ) (U : ∀ j, Basis (d j)) :
    ∑ a, familyBorn ψ U a = familyEnergy ψ := by
  classical
  let M (a z : FamilyWord d) := ∏ j, star ((U j).coef (z j) (a j))
  have hm (z w : FamilyWord d) : (∑ a, star (M a z) * M a w) = if z = w then 1 else 0 := by
    simp only [M,star_prod,star_star,← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (j : I) (b : Fin (d j)) => (U j).coef (z j) b * star ((U j).coef (w j) b))]
    simp_rw [fun j => rank_basis_row_inner (U j) (z j) (w j)]
    by_cases h : z = w
    · subst w; simp
    · have H : ∃ j, z j ≠ w j := by
        by_contra! hn
        exact h (funext hn)
      obtain ⟨j,hj⟩ := H
      rw [if_neg h]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
  exact rankLeafAmplitude_parseval M ψ hm

section Split
variable (S : Finset I)
abbrev LeftWord (S : Finset I) (d : I → ℕ) := FamilyWord (fun j : S => d j.val)
abbrev RightWord (S : Finset I) (d : I → ℕ) := FamilyWord (fun j : (Sᶜ : Finset I) => d j.val)

private theorem split_kernel (U : ∀ j, Basis (d j)) (z a : FamilyWord d) :
    (∏ j, star ((U j).coef (z j) (a j))) =
      (∏ j : S, star ((U j.val).coef ((restrict S z) j) ((restrict S a) j))) *
      (∏ j : (Sᶜ : Finset I), star ((U j.val).coef ((restrict Sᶜ z) j) ((restrict Sᶜ a) j))) := by
  let f (j : I) := star ((U j).coef (z j) (a j))
  change (∏ j, f j) = (∏ j : S, f j.val) * (∏ j : (Sᶜ : Finset I), f j.val)
  exact (Finset.prod_mul_prod_compl S f).symm.trans
    (congrArg₂ (· * ·) (Finset.prod_coe_sort S f).symm (Finset.prod_coe_sort Sᶜ f).symm)

private theorem split_restrict_left (z : LeftWord S d × RightWord S d) :
    restrict S ((splitOutcome S (fun j => Fin (d j))).symm z) = z.1 :=
  congrArg Prod.fst ((splitOutcome S (fun j => Fin (d j))).apply_symm_apply z)

private theorem split_restrict_right (z : LeftWord S d × RightWord S d) :
    restrict Sᶜ ((splitOutcome S (fun j => Fin (d j))).symm z) = z.2 :=
  congrArg Prod.snd ((splitOutcome S (fun j => Fin (d j))).apply_symm_apply z)

noncomputable def familyPartial (ψ : FamilyWord d → ℂ)
    (U : ∀ j : S, Basis (d j.val)) (a : LeftWord S d) (z : RightWord S d) : ℂ :=
  ∑ y : LeftWord S d, (∏ j, star ((U j).coef (y j) (a j))) *
    ψ ((splitOutcome S (fun j => Fin (d j))).symm (y,z))

/-- Condense product-basis measurement into first measuring the selected
set; the remaining coordinates form an unnormalized fiber. -/
theorem familyAmplitude_split (ψ : FamilyWord d → ℂ)
    (U : ∀ j, Basis (d j)) (a : FamilyWord d) :
    familyAmplitude ψ U a =
      familyAmplitude (familyPartial S ψ (fun j => U j.val) (restrict S a))
        (fun j : (Sᶜ : Finset I) => U j.val) (restrict Sᶜ a) := by
  classical
  unfold familyAmplitude familyPartial
  simp_rw [split_kernel S U]
  rw [← (splitOutcome S (fun j => Fin (d j))).symm.sum_comp,Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [split_restrict_left S (y,z),split_restrict_right S (y,z)]
  ring

noncomputable local instance (P : Prop) : Decidable P := Classical.propDecidable P

/-- The exact marginal identity. The settings outside S disappear by
Parseval, which gives nonsignalling on an arbitrary group of parties. -/
theorem familyBorn_marginal (ψ : FamilyWord d → ℂ)
    (U : ∀ j, Basis (d j)) (a : LeftWord S d) :
    (∑ b : FamilyWord d, if restrict S b = a then familyBorn ψ U b else 0) =
      familyEnergy (familyPartial S ψ (fun j => U j.val) a) := by
  classical
  unfold familyBorn
  simp_rw [familyAmplitude_split S ψ U]
  rw [← (splitOutcome S (fun j => Fin (d j))).symm.sum_comp,Fintype.sum_prod_type]
  simp_rw [split_restrict_left S,split_restrict_right S]
  rw [Finset.sum_eq_single a]
  · simp only [if_pos rfl,if_true]
    exact familyParseval (familyPartial S ψ (fun j => U j.val) a) (fun j => U j.val)
  · intro x _ hx; simp [hx]
  · simp

theorem familyBorn_nonsignalling {X : I → Type}
    (ψ : FamilyWord d → ℂ) (menu : ∀ j, X j → Basis (d j)) :
    NoSignalling (fun x a => familyBorn ψ (fun j => menu j (x j)) a) := by
  classical
  intro S x y b hxy
  dsimp only
  have H := fun (t : Config X) => familyBorn_marginal S ψ (fun j => menu j (t j)) b
  have hM : (fun j : S => menu j.val (x j.val)) = (fun j : S => menu j.val (y j.val)) := by
    funext j
    exact congrArg (menu j.val) (congrFun hxy j)
  have hEq : familyEnergy (familyPartial S ψ (fun j => menu j.val (x j.val)) b) =
      familyEnergy (familyPartial S ψ (fun j => menu j.val (y j.val)) b) :=
    congrArg (fun B => familyEnergy (familyPartial S ψ B b)) hM
  refine Eq.trans ?_ ((H x).trans (hEq.trans ((H y).symm.trans ?_)))
  · apply Finset.sum_congr rfl
    intro a _
    by_cases h : restrict S a = b <;> simp [h]
  · apply Finset.sum_congr rfl
    intro a _
    by_cases h : restrict S a = b <;> simp [h]

theorem familyEnergy_factor (ψ : FamilyWord d → ℂ) (f : LeftWord S d → ℂ) (g : RightWord S d → ℂ)
    (h : ∀ z, ψ z = f (restrict S z) * g (restrict Sᶜ z)) :
    familyEnergy ψ = familyEnergy f * familyEnergy g := by
  classical
  unfold familyEnergy
  simp_rw [h,norm_mul,mul_pow]
  rw [← (splitOutcome S (fun j => Fin (d j))).symm.sum_comp,Fintype.sum_prod_type]
  simp_rw [split_restrict_left S,split_restrict_right S,← Finset.mul_sum,← Finset.sum_mul]

theorem familyBorn_factor (ψ : FamilyWord d → ℂ) (f : LeftWord S d → ℂ) (g : RightWord S d → ℂ)
    (h : ∀ z, ψ z = f (restrict S z) * g (restrict Sᶜ z))
    (U : ∀ j, Basis (d j)) (a : FamilyWord d) :
    familyBorn ψ U a =
      familyBorn f (fun j : S => U j.val) (restrict S a) *
      familyBorn g (fun j : (Sᶜ : Finset I) => U j.val) (restrict Sᶜ a) := by
  classical
  have H (z : RightWord S d) :
      familyPartial S ψ (fun j : S => U j.val) (restrict S a) z =
        familyAmplitude f (fun j : S => U j.val) (restrict S a) * g z := by
    unfold familyPartial familyAmplitude
    simp_rw [h,split_restrict_left S,split_restrict_right S,← mul_assoc,← Finset.sum_mul]
  have Ha :
      familyAmplitude ψ U a =
        familyAmplitude f (fun j : S => U j.val) (restrict S a) *
        familyAmplitude g (fun j : (Sᶜ : Finset I) => U j.val) (restrict Sᶜ a) := by
    rw [familyAmplitude_split S]
    unfold familyAmplitude
    simp_rw [H,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    simp only [familyAmplitude]
    ring
  rw [familyBorn,Ha,norm_mul,mul_pow]
  rfl

end Split

end SingleCopyGisin
#print axioms SingleCopyGisin.familyBorn_nonsignalling
#print axioms SingleCopyGisin.familyBorn_factor
