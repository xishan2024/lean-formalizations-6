module

public import OutsidePairBridge

@[expose] public section

namespace SingleCopyGisin
open scoped BigOperators Matrix
variable {n : ℕ}

namespace PairFrame

/-- Keep the particular right Schmidt basis furnished by the geometric
    pencil argument. Recover a matching left basis, with the correct
    phases and sorted positive diagonal coefficients. -/
noncomputable def chart_of_prescribed_right
    (F : QubitFrame n) (ψ : QubitState n) (R : Basis 2)
    (p : Fin 2 → ℝ) (hp : 0 < p 1) (hp' : p 1 ≤ p 0)
    (H : ∀ a b : Fin 2,
      (∑ i : Fin 2,
        star (F.pairAmplitude ψ (computationalBasis 2) R i a) *
          F.pairAmplitude ψ (computationalBasis 2) R i b) =
        if a = b then (p a : ℂ) else 0) :
    PairSchmidtChart F (born ψ) := by
  let A a b := F.pairAmplitude ψ (computationalBasis 2) R a b
  let r j := (Real.sqrt (p j) : ℂ)
  have ppos (j : Fin 2) : 0 < p j := by
    fin_cases j
    · exact hp.trans_le hp'
    · exact hp
  have rne (j : Fin 2) : r j ≠ 0 := by dsimp [r]; exact_mod_cast (Real.sqrt_pos.mpr (ppos j)).ne'
  have rstar (j : Fin 2) : star (r j) = r j := Complex.conj_ofReal _
  have rsq (j : Fin 2) : r j * r j = p j := by
    dsimp [r]
    rw [← pow_two,← Complex.ofReal_pow,Real.sq_sqrt (ppos j).le]
  let L : Basis 2 := {
    coef := fun i j => A i j / r j
    inner := by
      intro a b
      simp_rw [star_div₀,rstar,div_mul_div_comm,← Finset.sum_div]
      change (∑ i, star (A i a) * A i b) / (r a * r b) = _
      rw [show (∑ i, star (A i a) * A i b) = if a = b then (p a : ℂ) else 0 from H a b]
      by_cases hab : a = b
      · subst b; simp [rsq,(ppos a).ne']
      · simp [hab] }
  refine F.chartOfDiagonal ψ L R p hp hp' (fun a b => ?_)
  have H' := F.pairAmplitude_change_basis ψ (computationalBasis 2) R L (computationalBasis 2) a b
  have hL : basisComp (computationalBasis 2) L = L := by
    have Hc : (basisComp (computationalBasis 2) L).coef = L.coef := by
      funext i j
      simp [basisComp,computationalBasis,HighRank.unitCoord,ite_mul]
    generalize h₁ : L = L₁ at Hc ⊢
    generalize h₂ : basisComp (computationalBasis 2) L₁ = L₂ at Hc ⊢
    cases L₁; cases L₂; cases Hc; rfl
  rw [hL,basisComp_computational_right] at H'
  rw [H']
  have Hr (i : Fin 2) :
      (∑ j : Fin 2, star (L.coef i a) * star ((computationalBasis 2).coef j b) * A i j) =
        star (L.coef i a) * A i b := by
    classical
    rw [Finset.sum_eq_single b]
    · simp [computationalBasis,HighRank.unitCoord]
    · intro j _ hj; simp [computationalBasis,HighRank.unitCoord,hj]
    · simp
  change (∑ i, ∑ j, star (L.coef i a) * star ((computationalBasis 2).coef j b) * A i j) = _
  simp_rw [Hr]
  change (∑ i, star (A i a / r a) * A i b) = _
  simp_rw [star_div₀,rstar,div_mul_eq_mul_div,← Finset.sum_div]
  rw [show (∑ i, star (A i a) * A i b) = if a = b then (p a : ℂ) else 0 from H a b]
  by_cases hab : a = b
  · subst b
    rw [if_pos rfl,if_pos rfl,← rsq,mul_div_cancel_right₀ _ (rne a)]
  · simp [hab]

@[simp] theorem chart_of_prescribed_right_right
    (F : QubitFrame n) (ψ : QubitState n) (R : Basis 2)
    (p : Fin 2 → ℝ) (hp : 0 < p 1) (hp' : p 1 ≤ p 0)
    (H : ∀ a b : Fin 2,
      (∑ i : Fin 2, star (F.pairAmplitude ψ (computationalBasis 2) R i a) *
        F.pairAmplitude ψ (computationalBasis 2) R i b) =
          if a = b then (p a : ℂ) else 0) :
    (F.chart_of_prescribed_right ψ R p hp hp' H).right = R := rfl

/-- Entry of the original two-qubit reduced operator at the second party.
    The convention agrees with manuscript Eq. (12), not the transposed
    coefficient Gram convention used when checking columns of a basis. -/
noncomputable def reducedSecond (F : QubitFrame n) (ψ : QubitState n) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun a b => ∑ i, F.pairAmplitude ψ (computationalBasis 2) (computationalBasis 2) i a *
    star (F.pairAmplitude ψ (computationalBasis 2) (computationalBasis 2) i b)

theorem pairAmplitude_change_second (F : QubitFrame n) (ψ : QubitState n) (R : Basis 2) (i a : Fin 2) :
    F.pairAmplitude ψ (computationalBasis 2) R i a =
      ∑ b, star (R.coef b a) * F.pairAmplitude ψ (computationalBasis 2) (computationalBasis 2) i b := by
  classical
  have hc : basisComp (computationalBasis 2) R = R := by
    have H : (basisComp (computationalBasis 2) R).coef = R.coef := by
      funext i j; simp [basisComp,computationalBasis,HighRank.unitCoord,ite_mul]
    generalize hW : basisComp (computationalBasis 2) R = W at H ⊢
    cases W; cases R; cases H; rfl
  have H := F.pairAmplitude_change_basis ψ (computationalBasis 2) (computationalBasis 2)
    (computationalBasis 2) R i a
  rw [hc,basisComp_computational_right] at H
  rw [H]
  rw [Finset.sum_eq_single i]
  · simp [computationalBasis,HighRank.unitCoord]
  · intro j _ hj; simp [computationalBasis,HighRank.unitCoord,hj]
  · simp

theorem reducedSecond_coordinate (F : QubitFrame n) (ψ : QubitState n) (R : Basis 2) (a b : Fin 2) :
    ((Matrix.of R.coef)ᴴ * F.reducedSecond ψ * Matrix.of R.coef) a b =
      ∑ i : Fin 2, F.pairAmplitude ψ (computationalBasis 2) R i a *
        star (F.pairAmplitude ψ (computationalBasis 2) R i b) := by
  have H (i j : Fin 2) := F.pairAmplitude_change_second ψ R i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, reducedSecond,
    H]
  simp_rw [star_sum,star_mul,star_star, Finset.mul_sum, Finset.sum_mul]
  simp only [Fin.sum_univ_two]
  ring

/-- The geometric pencil need only specify the smaller-eigenvalue column
    of a diagonalizing basis for the physical reduced operator. -/
noncomputable def chartOfReducedSecond
    (F : QubitFrame n) (ψ : QubitState n) (R : Basis 2)
    (p : Fin 2 → ℝ) (hp : 0 < p 1) (hp' : p 1 ≤ p 0)
    (H : (Matrix.of R.coef)ᴴ * F.reducedSecond ψ * Matrix.of R.coef =
        Matrix.diagonal (fun j => (p j : ℂ))) :
    PairSchmidtChart F (born ψ) :=
  F.chart_of_prescribed_right ψ R p hp hp' (fun a b => by
    have H' := congrFun (congrFun H b) a
    rw [F.reducedSecond_coordinate ψ R b a] at H'
    simp_rw [mul_comm (F.pairAmplitude ψ (computationalBasis 2) R _ b)] at H'
    by_cases hab : a = b
    · subst b; simpa [Matrix.diagonal_apply] using H'
    · simpa [Matrix.diagonal_apply,Ne.symm hab,hab] using H')

@[simp] theorem chartOfReducedSecond_right (F : QubitFrame n) (ψ : QubitState n) (R : Basis 2)
    (p : Fin 2 → ℝ) (hp : 0 < p 1) (hp' : p 1 ≤ p 0)
    (H : (Matrix.of R.coef)ᴴ * F.reducedSecond ψ * Matrix.of R.coef =
      Matrix.diagonal (fun j => (p j : ℂ))) :
    (F.chartOfReducedSecond ψ R p hp hp' H).right = R := rfl

def flipFrame (F : QubitFrame n) : QubitFrame n :=
  ⟨F.second,F.first,F.distinct.symm,F.input,F.outcome⟩

theorem flipFrame_input (F : QubitFrame n) (U V : Basis 2) :
    F.flipFrame.inputAt V U = F.inputAt U V := (F.inputAt_first U V).symm

theorem flipFrame_outcome (F : QubitFrame n) (a b : Fin 2) :
    F.flipFrame.outcomeAt b a = F.outcomeAt a b := by
  funext j
  by_cases h₁ : j = F.first
  · subst j; simp [flipFrame,outcomeAt,F.distinct]
  · by_cases h₂ : j = F.second
    · subst j; simp [flipFrame,outcomeAt,F.distinct.symm]
    · simp [flipFrame,outcomeAt,h₁,h₂]

theorem flipFrame_amplitude (F : QubitFrame n) (ψ : QubitState n) (U V : Basis 2) (a b : Fin 2) :
    F.flipFrame.pairAmplitude ψ V U b a = F.pairAmplitude ψ U V a b := by
  unfold pairAmplitude
  rw [F.flipFrame_input,F.flipFrame_outcome]

theorem qubitDiagAmplitude_flip (p : Fin 2 → ℝ) (U V : Basis 2) (a b : Fin 2) :
    qubitDiagAmplitude p U V a b = qubitDiagAmplitude p V U b a := by
  unfold qubitDiagAmplitude
  apply Finset.sum_congr rfl
  intro j _; ring

noncomputable def flipSchmidtChart (F : QubitFrame n) {P : BinTable (I := Fin n) (fun _ => Basis 2)}
    (S : PairSchmidtChart F.flipFrame P) : PairSchmidtChart F P where
  weight := S.weight
  nonzero := S.nonzero
  ordered := S.ordered
  left := S.right
  right := S.left
  identity U V a b := by
    have H := S.identity V U b a
    rw [F.flipFrame_input,F.flipFrame_outcome,
      qubitDiagAmplitude_flip S.weight V U b a] at H
    exact H

/-- The first-party reduced operator in the physical computational frame. -/
noncomputable def reducedFirst (F : QubitFrame n) (ψ : QubitState n) :
    Matrix (Fin 2) (Fin 2) ℂ := F.flipFrame.reducedSecond ψ

/-- The symmetric construction preserves the specified first-party basis,
    so the newly added (second) party can be open in the next step. -/
noncomputable def chartOfReducedFirst
    (F : QubitFrame n) (ψ : QubitState n) (L : Basis 2)
    (p : Fin 2 → ℝ) (hp : 0 < p 1) (hp' : p 1 ≤ p 0)
    (H : (Matrix.of L.coef)ᴴ * F.reducedFirst ψ * Matrix.of L.coef =
        Matrix.diagonal (fun j => (p j : ℂ))) :
    PairSchmidtChart F (born ψ) :=
  F.flipSchmidtChart (F.flipFrame.chartOfReducedSecond ψ L p hp hp' H)

@[simp] theorem chartOfReducedFirst_left
    (F : QubitFrame n) (ψ : QubitState n) (L : Basis 2)
    (p : Fin 2 → ℝ) (hp : 0 < p 1) (hp' : p 1 ≤ p 0)
    (H : (Matrix.of L.coef)ᴴ * F.reducedFirst ψ * Matrix.of L.coef =
        Matrix.diagonal (fun j => (p j : ℂ))) :
    (F.chartOfReducedFirst ψ L p hp hp' H).left = L := rfl

end PairFrame
end SingleCopyGisin

#print axioms SingleCopyGisin.PairFrame.chart_of_prescribed_right

#print axioms SingleCopyGisin.PairFrame.chartOfReducedFirst
#print axioms SingleCopyGisin.PairFrame.chartOfReducedSecond
