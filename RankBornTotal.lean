module

public import RankBorn
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

open scoped BigOperators Matrix

namespace SingleCopyGisin
noncomputable def rankLeafAmplitude {L Z : Type*} [Fintype Z] (M : L → Z → ℂ) (s : Z → ℂ) (l : L) : ℂ :=
  ∑ z, M l z * s z
section LeafParseval
variable {Z L : Type*} [Fintype Z] [Fintype L] [DecidableEq Z]

theorem rankLeafAmplitude_inner (M : L → Z → ℂ) (s u : Z → ℂ)
    (hM : ∀ z w, (∑ l, (star (M l z)) * M l w) = if z = w then 1 else 0) :
    (∑ l, star (rankLeafAmplitude M s l) * rankLeafAmplitude M u l) =
      ∑ z, star (s z) * u z := by
  classical
  calc
    _ = ∑ l : L, ∑ z : Z, ∑ w : Z, (star (s z) * u w) * (star (M l z) * M l w) := by
      apply Finset.sum_congr rfl
      intro l _
      simp only [rankLeafAmplitude, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro z _
      apply Finset.sum_congr rfl
      intro w _
      ring
    _ = ∑ z : Z, ∑ w : Z, (star (s z) * u w) * ∑ l : L, star (M l z) * M l w := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro z _
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro z _
      simp only [hM, mul_ite, mul_one, mul_zero]
      simp

theorem rankLeafAmplitude_parseval (M : L → Z → ℂ) (s : Z → ℂ)
    (hM : ∀ z w, (∑ l, (star (M l z)) * M l w) = if z = w then 1 else 0) :
    (∑ l, ‖rankLeafAmplitude M s l‖ ^ 2) = ∑ z, ‖s z‖ ^ 2 := by
  have h := rankLeafAmplitude_inner M s s hM
  have hnorm (z : ℂ) : star z * z = (↑(‖z‖ ^ 2) : ℂ) := by
    rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
    rfl
  simp only [hnorm, ← Complex.ofReal_sum] at h
  exact Complex.ofReal_injective h

end LeafParseval
#print axioms rankLeafAmplitude_parseval


variable {k : ℕ}
theorem rank_basis_row_inner (V : Basis k) (a b : Fin k) :
    (∑ z, V.coef a z * star (V.coef b z)) = if a = b then 1 else 0 := by
  classical
  let M : Matrix (Fin k) (Fin k) ℂ := V.coef
  have h : Mᴴ * M = 1 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.one_apply]
    simp only [Matrix.conjTranspose_apply]
    exact V.inner i j
  have hh : M * Mᴴ = 1 := mul_eq_one_comm.mp h
  have hrow := congrArg (fun N : Matrix (Fin k) (Fin k) ℂ => N a b) hh
  simp only [Matrix.mul_apply,Matrix.one_apply,Matrix.conjTranspose_apply] at hrow
  exact hrow

variable {n : ℕ} {d : Fin n → ℕ}

theorem born_sum_eq_one_rank (ψ : PureState d) (U : (i : Fin n) → Basis (d i)) :
    ∑ a, born ψ U a = 1 := by
  classical
  let M (a z : Word d) := ∏ j, star ((U j).coef (z j) (a j))
  have hm (z w : Word d) : (∑ a, star (M a z) * M a w) = if z = w then 1 else 0 := by
    simp only [M,star_prod,star_star,← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (j : Fin n) (b : Fin (d j)) => (U j).coef (z j) b * star ((U j).coef (w j) b))]
    simp_rw [fun j => rank_basis_row_inner (U j) (z j) (w j)]
    by_cases h : z = w
    · subst w; simp
    · have H : ∃ j, z j ≠ w j := by
        by_contra! hn
        exact h (funext hn)
      obtain ⟨j,hj⟩ := H
      rw [if_neg h]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
  exact (rankLeafAmplitude_parseval M ψ.amp hm).trans ψ.norm_one

end SingleCopyGisin
#print axioms SingleCopyGisin.born_sum_eq_one_rank
