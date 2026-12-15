module

public import SvetlichnyBalance

@[expose] public section

namespace SingleCopyGisin.Svetlichny
open scoped BigOperators
noncomputable section

variable {R B : Type} [Fintype R] [Fintype B]
variable {w : R → ℝ} {S : R → Vec → Prop} {m n : ℕ} {d : Fin n → ℕ}

structure Tests (S : R → Vec → Prop) where
  edge : R → R → Prop
  refl : ∀ i, edge i i
  symm : ∀ i j, edge i j → edge j i
  root : R
  connected : ∀ i, Relation.ReflTransGen edge root i
  f : R → Vec → ℝ
  nonneg : ∀ i v, dot v v = 1 → 0 ≤ f i v
  total : ∀ v, dot v v = 1 → ∑ i, f i v = 1
  support : ∀ i j v, dot v v = 1 → edge i j → f j v ≠ 0 → S i v

namespace Tests
variable (F : Tests S) (N : Ensemble B)

def average (j : R) := ∑ b, N.p b * F.f j (N.t b)

theorem total_average : ∑ j, F.average N j = 1 := by
  unfold average
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, F.total _ (N.unit _),mul_one,N.total]

theorem couple (hw : ∀ i, 0 < w i) (hq : ∀ i, 0 < F.average N i)
    (D : Redistribution F.edge w (F.average N)) : Nonempty (Coupling w N S) := by
  let g := fun i b => ∑ j, D.flow i j / F.average N j * (N.p b * F.f j (N.t b))
  have gn (i b) : 0 ≤ g i b :=
    Finset.sum_nonneg fun j _ => mul_nonneg (div_nonneg (D.nonneg i j) (hq j).le)
      (mul_nonneg (N.nonneg b) (F.nonneg j _ (N.unit b)))
  have gr (i) : ∑ b, g i b = w i := by
    unfold g
    rw [Finset.sum_comm,← D.row i]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.mul_sum]
    exact div_mul_cancel₀ _ (hq j).ne'
  have gc (b) : ∑ i, g i b = N.p b := by
    unfold g
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul,← Finset.sum_div,D.col,div_self (hq _).ne',one_mul,
      ← Finset.mul_sum,F.total _ (N.unit _),mul_one]
  let K : Response R B :=
    ⟨fun i b => g i b / w i, fun i b => div_nonneg (gn i b) (hw i).le, by
      intro i
      rw [← Finset.sum_div,gr,div_self (hw i).ne']⟩
  refine ⟨⟨K,?_,?_⟩⟩
  · intro b
    simp only [K,mul_div_cancel₀ _ (hw _).ne',gc]
  · intro i b h
    by_contra hn
    apply h
    change g i b / w i = 0
    suffices g i b = 0 by rw [this,zero_div]
    apply Finset.sum_eq_zero
    intro j _
    by_cases he : D.flow i j = 0
    · simp [he]
    have hz : F.f j (N.t b) = 0 := by
      by_contra ha
      exact hn (F.support i j _ (N.unit b) (D.support _ _ he) ha)
    simp [hz]

theorem tolerance (hw : ∀ i, 0 < w i) (ht : ∑ i, w i = 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (B : Type) [Fintype B] (N : Ensemble B),
      (∀ i, |F.average N i - w i| < ε) → Nonempty (Coupling w N S) := by
  obtain ⟨ε,hε,h⟩ := Redistribution.nearby F.refl F.symm F.root F.connected hw ht
  refine ⟨ε,hε,?_⟩
  intro B _ N he
  obtain ⟨hq,⟨D⟩⟩ := h _ (F.total_average N) he
  exact F.couple N hw hq D

def Accurate (w : R → ℝ) (V : Encoder d) (ε : ℝ) : Prop :=
  ∀ (B : Fin n → Type) [∀ i, Fintype (B i)] (M : ∀ i, Frame (Fin (d i)) (B i)) (i : R),
    |F.average (transposeBloch (compress V (productFrame M))) i - w i| < ε

theorem sufficient (C : Tiling w S m) (hw : ∀ i, 0 < w i) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {n : ℕ} {d : Fin n → ℕ} (V : Encoder d),
      F.Accurate w V ε → ProductMatching V := by
  obtain ⟨ε,hε,h⟩ := F.tolerance hw C.sum
  refine ⟨ε,hε,?_⟩
  intro n d V hv
  refine Covers.matching ?_ C
  intro B _ M
  exact h _ _ (hv B M)

end Tests
end
end SingleCopyGisin.Svetlichny
