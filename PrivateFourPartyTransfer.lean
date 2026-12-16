module

public import PrivateFourPartyWindows
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

namespace SingleCopyGisin.Svetlichny.PrivateFourParty
open scoped BigOperators Matrix
noncomputable section

variable {B : Type} [Fintype B]

/-- Coordinate zero is mass; the other three are the unnormalized Bloch first moment. -/
def liftedBloch (v : Vec) : Fin 4 → ℝ := Fin.cases 1 v

def massMoment (v : B → Vec) (p : B → ℝ) : Fin 4 → ℝ :=
  fun j => ∑ b, p b * liftedBloch (v b) j

def overlapMomentMatrix (v : B → Vec) (bump : Fin 4 → B → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  fun j k => massMoment v (bump k) j

theorem massMoment_add (v : B → Vec) (p q : B → ℝ) :
    massMoment v (fun b => p b + q b) = massMoment v p + massMoment v q := by
  funext j
  simp only [massMoment,add_mul,Finset.sum_add_distrib,Pi.add_apply]

theorem massMoment_sub (v : B → Vec) (p q : B → ℝ) :
    massMoment v (fun b => p b - q b) = massMoment v p - massMoment v q := by
  funext j
  simp only [massMoment,sub_mul,Finset.sum_sub_distrib,Pi.sub_apply]

/-- The four-bump transfer realizes a prescribed total and first-moment change. -/
theorem massMoment_bump_transfer (v : B → Vec) (bump : Fin 4 → B → ℝ)
    (coef : Fin 4 → ℝ) :
    massMoment v (fun b => ∑ k, coef k * bump k b) =
      (overlapMomentMatrix v bump) *ᵥ coef := by
  funext j
  simp only [massMoment,Matrix.mulVec,dotProduct,overlapMomentMatrix,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- Enough room in both caps and an invertible four-moment matrix yield a
nonnegative exact overlap correction. The inverse bound is quantitative:
each coordinate of the change may be at most the reciprocal of one plus
the sum of the absolute inverse entries in every row. -/
theorem exact_overlap_transfer (v : B → Vec) (bump : Fin 4 → B → ℝ)
    (p q : B → ℝ) (δ : Fin 4 → ℝ) (hunit : IsUnit (overlapMomentMatrix v bump).det)
    (hb : ∀ k b, 0 ≤ bump k b)
    (hp : ∀ b, ∑ k, bump k b ≤ p b) (hq : ∀ b, ∑ k, bump k b ≤ q b)
    (hsmall : ∀ j, (∑ k, |((overlapMomentMatrix v bump)⁻¹) j k|) *
      (Finset.univ.sup' Finset.univ_nonempty (fun l => |δ l|)) ≤ 1) :
    ∃ p' q' : B → ℝ, (∀ b, 0 ≤ p' b) ∧ (∀ b, 0 ≤ q' b) ∧
      (∀ b, p' b + q' b = p b + q b) ∧
      massMoment v p' = massMoment v p + δ ∧
      massMoment v q' = massMoment v q - δ := by
  let M := overlapMomentMatrix v bump
  let c := M⁻¹ *ᵥ δ
  let T := fun b => ∑ k, c k * bump k b
  have hc (j : Fin 4) : |c j| ≤ 1 := by
    change |∑ k, M⁻¹ j k * δ k| ≤ 1
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp_rw [abs_mul]
    refine (Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left
      (Finset.le_sup' (fun l => |δ l|) (Finset.mem_univ k)) (abs_nonneg _))).trans ?_
    let row : Fin 4 → ℝ := fun i => |M⁻¹ j i|
    let W := Finset.univ.sup' Finset.univ_nonempty (fun l => |δ l|)
    change (∑ i, row i * W) ≤ 1
    calc
      _ = (∑ i, row i) * W := (Finset.sum_mul Finset.univ row W).symm
      _ ≤ 1 := hsmall j
  have hT (b : B) : |T b| ≤ ∑ k, bump k b := by
    change |∑ k, c k * bump k b| ≤ _
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul,abs_of_nonneg (hb k b)]
    simpa using mul_le_mul_of_nonneg_right (hc k) (hb k b)
  have hm : massMoment v T = δ := by
    rw [massMoment_bump_transfer v bump c]
    change M *ᵥ (M⁻¹ *ᵥ δ) = δ
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hunit,Matrix.one_mulVec]
  refine ⟨fun b => p b + T b,fun b => q b - T b,?_,?_,?_,?_,?_⟩
  · intro b
    linarith [(abs_le.mp (hT b)).1,hp b]
  · intro b
    linarith [(abs_le.mp (hT b)).2,hq b]
  · intro b
    ring
  · rw [massMoment_add,hm]
  · rw [massMoment_sub,hm]

end
end SingleCopyGisin.Svetlichny.PrivateFourParty
