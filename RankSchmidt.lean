module

public import RankBorn

@[expose] public section

namespace SingleCopyGisin
open scoped BigOperators
variable {n : ℕ} {d : Fin n → ℕ}

noncomputable def onePartyGram (ψ : PureState d) (i : Fin n) (k l : Fin (d i)) : ℂ :=
  ∑ z : RWord d i, star (ψ.amp (joinAt i k z)) * ψ.amp (joinAt i l z)

/-- The contraction inner product is exactly the Gram form of the deleted
party, with physical bra conjugation accounted for separately. -/
theorem rankContract_inner_eq_gram (ψ : PureState d) (i : Fin n) (u v : Fin (d i) → ℂ) :
    (∑ z : RWord d i, star (rankContract ψ i u z) * rankContract ψ i v z) =
    ∑ k, ∑ l, (star (u k) * v l) * onePartyGram ψ i k l := by
  classical
  simp only [rankContract, star_sum, star_mul]
  simp_rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  rw [onePartyGram,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  ring

theorem physical_contractions_inner_of_schmidt (ψ : PureState d) (i : Fin n)
    (p : Fin (d i) → ℝ)
    (hp : ∀ k l, onePartyGram ψ i k l = if k = l then (p k : ℂ) else 0)
    (u v : Fin (d i) → ℂ) :
    (∑ z : RWord d i, star (rankContract ψ i (fun k => star (u k)) z) *
      rankContract ψ i (fun k => star (v k)) z) =
    ∑ k, star (v k) * ((p k : ℂ) * u k) := by
  classical
  rw [rankContract_inner_eq_gram]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_eq_single k]
  · rw [hp,if_pos rfl,star_star]
    ring
  · intro l _ hl
    rw [hp,if_neg hl.symm,mul_zero]
  · simp

end SingleCopyGisin
#print axioms SingleCopyGisin.physical_contractions_inner_of_schmidt
