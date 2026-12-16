module

public import PrivateFourPartyTransfer
public import SvetlichnyBalance

@[expose] public section

namespace SingleCopyGisin.Svetlichny.PrivateFourParty
open scoped BigOperators Matrix
noncomputable section
variable {I B : Type} [Fintype I] [Fintype B]

/-- The path transfers route arbitrary simultaneous four-coordinate
zero-total discrepancies using only overlap edges. -/
theorem overlap_network_drift (E : I → I → Prop) (root : I)
    (hs : ∀ i j, E i j → E j i) (hc : ∀ i, Relation.ReflTransGen E root i)
    (δ : I → Fin 4 → ℝ) (ht : ∀ k, ∑ i, δ i k = 0) :
    ∃ F : I → I → Fin 4 → ℝ,
      (∀ i j k, F i j k = -F j i k) ∧
      (∀ i j, ¬E i j → ∀ k, F i j k = 0) ∧
      (∀ j k, ∑ i, F i j k = δ j k) := by
  classical
  choose P hanti hsupport hcol using fun i => Redistribution.path hs (hc i)
  let F := fun i j k => ∑ u, δ u k * P u i j
  refine ⟨F,?_,?_,?_⟩
  · intro i j k
    dsimp [F]
    conv_lhs => arg 2; ext u; rw [hanti u i j,mul_neg]
    rw [Finset.sum_neg_distrib]
  · intro i j h k
    simp [F,hsupport _ i j h]
  · intro j k
    dsimp [F]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,hcol,mul_sub,Finset.sum_sub_distrib,mul_ite,mul_one,mul_zero]
    by_cases hj : j = root <;> simp [eq_comm,hj,ht k]

/-- Correct all cap masses and first moments simultaneously. Each signed
edge transfer uses its symmetric four-bump moment matrix, and the sum of
all bumps incident to a cap fits in that cap's allocation. -/
theorem apply_overlap_network (v : B → Vec) (p : I → B → ℝ)
    (bump : I → I → Fin 4 → B → ℝ) (T : I → I → Fin 4 → ℝ)
    (δ : I → Fin 4 → ℝ)
    (hs : ∀ i j, bump i j = bump j i)
    (hb : ∀ i j k b, 0 ≤ bump i j k b)
    (hp : ∀ i b, ∑ j, ∑ k, bump i j k b ≤ p i b)
    (ht : ∀ i j k, T i j k = -T j i k)
    (hsum : ∀ j k, ∑ i, T i j k = δ j k)
    (hunit : ∀ i j, T i j ≠ 0 → IsUnit (overlapMomentMatrix v (bump i j)).det)
    (hsmall : ∀ i j k,
      (∑ l, |((overlapMomentMatrix v (bump i j))⁻¹) k l|) *
        (Finset.univ.sup' Finset.univ_nonempty (fun l => |T i j l|)) ≤ 1) :
    ∃ q : I → B → ℝ, (∀ i b, 0 ≤ q i b) ∧
      (∀ b, ∑ i, q i b = ∑ i, p i b) ∧
      (∀ i, massMoment v (q i) = massMoment v (p i) + δ i) ∧
      (∀ i b, p i b = 0 → q i b = 0) := by
  classical
  let M := fun i j => overlapMomentMatrix v (bump i j)
  let c := fun i j => (M i j)⁻¹ *ᵥ T i j
  let u := fun i j b => ∑ k, c i j k * bump i j k b
  have hc : ∀ i j k, |c i j k| ≤ 1 := by
    intro i j k
    change |∑ l, (M i j)⁻¹ k l * T i j l| ≤ 1
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp_rw [abs_mul]
    refine (Finset.sum_le_sum (fun l _ => mul_le_mul_of_nonneg_left
      (Finset.le_sup' (fun m => |T i j m|) (Finset.mem_univ l)) (abs_nonneg _))).trans ?_
    let row : Fin 4 → ℝ := fun l => |(M i j)⁻¹ k l|
    let W := Finset.univ.sup' Finset.univ_nonempty (fun l => |T i j l|)
    change (∑ l, row l * W) ≤ 1
    calc
      _ = (∑ l, row l) * W := (Finset.sum_mul Finset.univ row W).symm
      _ ≤ 1 := hsmall i j k
  have hbound (i j : I) (b : B) : |u i j b| ≤ ∑ k, bump i j k b := by
    change |∑ k, c i j k * bump i j k b| ≤ _
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul,abs_of_nonneg (hb i j k b)]
    simpa using mul_le_mul_of_nonneg_right (hc i j k) (hb i j k b)
  have hanti (i j : I) (b : B) : u i j b = -u j i b := by
    dsimp [u,c,M]
    rw [hs i j]
    have hh : T i j = -(T j i) := funext (ht i j)
    rw [hh,Matrix.mulVec_neg,← Finset.sum_neg_distrib]
    simp only [Pi.neg_apply,neg_mul]
  have hmoment (i j : I) : massMoment v (u i j) = T i j := by
    change massMoment v (fun b => ∑ k, c i j k * bump i j k b) = T i j
    rw [massMoment_bump_transfer v (bump i j) (c i j)]
    change M i j *ᵥ ((M i j)⁻¹ *ᵥ T i j) = T i j
    by_cases h : T i j = 0
    · rw [h,Matrix.mulVec_zero,Matrix.mulVec_zero]
    · rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (hunit i j h),Matrix.one_mulVec]
  have hcharge (i : I) (b : B) : |∑ j, u j i b| ≤ p i b := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun j _ => hbound j i b)).trans ?_)
    simp_rw [fun j => hs j i]
    exact hp i b
  let q := fun i b => p i b + ∑ j, u j i b
  refine ⟨q,?_,?_,?_,?_⟩
  · intro i b
    dsimp [q]
    linarith [(abs_le.mp (hcharge i b)).1]
  · intro b
    have hzero : ∑ i, ∑ j, u j i b = 0 := by
      have he : ∑ i, ∑ j, u j i b = -(∑ i, ∑ j, u j i b) := by
        calc
          _ = ∑ j, ∑ i, u j i b := Finset.sum_comm
          _ = ∑ j, ∑ i, -u i j b := by
            exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => hanti j i b
          _ = -(∑ j, ∑ i, u i j b) := by simp_rw [Finset.sum_neg_distrib]
      linarith
    simp only [q,Finset.sum_add_distrib,hzero,add_zero]
  · intro i
    funext k
    change massMoment v (fun b => p i b + ∑ j, u j i b) k = _
    rw [massMoment_add]
    change massMoment v (p i) k + massMoment v (fun b => ∑ j, u j i b) k =
      massMoment v (p i) k + δ i k
    congr 1
    calc
      _ = ∑ j, massMoment v (u j i) k := by
        simp only [massMoment,Finset.sum_mul]
        rw [Finset.sum_comm]
      _ = δ i k := by simp_rw [hmoment]; exact hsum i k
  · intro i b hb'
    have hzero : ∑ j, u j i b = 0 := abs_eq_zero.mp
      (le_antisymm (by simpa [hb'] using hcharge i b) (abs_nonneg _))
    simp [q,hb',hzero]

end
end SingleCopyGisin.Svetlichny.PrivateFourParty
