module

public import PrivateFourPartyRobustness

@[expose] public section

namespace SingleCopyGisin.Svetlichny.PrivateFourParty
open scoped BigOperators Matrix
open Sphere
noncomputable section
variable {B : Type} [Fintype B]

/-- The overlap matrix itself, not just the matrix with normalized columns,
has its inverse bounded as soon as the four patches have uniformly positive
weight and small supports. -/
theorem overlap_inverse_uniform (z : Fin 4 → Sphere) (hz : IsUnit (anchorMatrix z).det) :
    ∃ ε K : ℝ, 0 < ε ∧ 0 ≤ K ∧ ∀ (bmin : ℝ), 0 < bmin →
      ∀ (B : Type) [Fintype B] (v : B → Vec) (bump : Fin 4 → B → ℝ),
      (∀ k b, 0 ≤ bump k b) →
      (∀ k, bmin ≤ ∑ b, bump k b) →
      (∀ k b, bump k b ≠ 0 → ∀ i, |v b i - (z k).val i| ≤ ε/2) →
      IsUnit (overlapMomentMatrix v bump).det ∧
        ∀ i, ∑ j, |((overlapMomentMatrix v bump)⁻¹) i j| ≤ K/bmin := by
  obtain ⟨ε,K,hε,hK,hclose⟩ := moment_matrix_neighborhood (anchorMatrix z) hz
  refine ⟨ε,K,hε,hK,?_⟩
  intro bmin hbmin B _ v bump hb hm hs
  let m : Fin 4 → ℝ := fun k => ∑ b, bump k b
  let A := overlapMomentMatrix v bump
  let T : Matrix (Fin 4) (Fin 4) ℝ := fun i k => A i k / m k
  have hm' (k) : 0 < m k := hbmin.trans_le (hm k)
  obtain ⟨hT,hK'⟩ := hclose T (normalized_column_close v bump z ε hε hb hm' hs)
  let D := Matrix.diagonal m
  have hD : IsUnit D.det := by
    unfold D
    rw [Matrix.det_diagonal]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun i _ => (hm' i).ne'))
  have he : A = T*D := by
    ext i j
    change A i j = (T * Matrix.diagonal m) i j
    rw [Matrix.mul_diagonal]
    change A i j = A i j / m j * m j
    exact (div_mul_cancel₀ _ (hm' j).ne').symm
  have hA : IsUnit A.det := by rw [he,Matrix.det_mul]; exact hT.mul hD
  have hi : A⁻¹ = D⁻¹*T⁻¹ := by
    apply Matrix.inv_eq_right_inv
    calc
      A * (D⁻¹*T⁻¹) = T*(D*D⁻¹)*T⁻¹ := by rw [he]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.mul_nonsing_inv _ hD,Matrix.mul_one,Matrix.mul_nonsing_inv _ hT]
  refine ⟨hA,?_⟩
  intro i
  have hD' : D⁻¹ = Matrix.diagonal (fun j => (m j)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    ext j l
    by_cases h : j = l
    · subst l
      simp [D,Matrix.diagonal_mul_diagonal,(hm' j).ne']
    · simp [D,Matrix.diagonal_mul_diagonal,Matrix.diagonal_apply_ne _ h,Matrix.one_apply_ne h]
  rw [hi,hD']
  simp only [Matrix.diagonal_mul,abs_mul, ← Finset.mul_sum,abs_inv,abs_of_pos (hm' i)]
  have hrecip : (m i)⁻¹ ≤ bmin⁻¹ := inv_anti₀ hbmin (hm i)
  rw [div_eq_mul_inv,mul_comm K]
  exact mul_le_mul hrecip (hK' i)
    (Finset.sum_nonneg fun _ _ => abs_nonneg _) (inv_nonneg.mpr hbmin.le)

end
end SingleCopyGisin.Svetlichny.PrivateFourParty
