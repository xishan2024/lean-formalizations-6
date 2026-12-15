module

public import SvetlichnyEncoding
public import RankRefinement

@[expose] public section

namespace SingleCopyGisin.Svetlichny
open scoped BigOperators
open HighRank
noncomputable section

variable {R Y B : Type} [Fintype R] [Fintype Y] [Fintype B]

structure Coupling (w : R → ℝ) (N : Ensemble B) (S : R → Vec → Prop) where
  K : Response R B
  sends : ∀ b, ∑ r, w r * K.prob r b = N.p b
  support : ∀ r b, K.prob r b ≠ 0 → S r (N.t b)

namespace Coupling
variable {w : R → ℝ} {S : R → Vec → Prop} {N : Y → Ensemble B}
variable (D : ∀ y, Coupling w (N y) S) [DecidableEq Y] [DecidableEq B]

def joint (r : R) (a : Y → B) := strategyWeight (fun y => (D y).K.prob r) a

theorem nonnegative (r : R) (a : Y → B) : 0 ≤ joint D r a :=
  strategyWeight_nonneg _ (fun y => (D y).K.nonneg r) _

theorem total (r : R) : ∑ a, joint D r a = 1 :=
  strategyWeight_total _ (fun y => (D y).K.total r)

omit [Fintype Y] [DecidableEq Y] [DecidableEq B] in
theorem fallback (y : Y) (r : R) : ∃ b, (D y).K.prob r b ≠ 0 := by
  obtain ⟨b,_,h⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show ∑ b, (D y).K.prob r b ≠ 0 by rw [(D y).K.total]; norm_num)
  exact ⟨b,h⟩

def readout (y : Y) (r : R) (a : Y → B) : B := by
  classical
  exact if joint D r a = 0 then Classical.choose (fallback D y r) else a y

omit [DecidableEq Y] [DecidableEq B] in
theorem allowed (y : Y) (r : R) (a : Y → B) :
    S r ((N y).t (readout D y r a)) := by
  apply (D y).support
  unfold readout
  split
  · exact Classical.choose_spec (fallback D y r)
  · rename_i h
    exact fun he => h (Finset.prod_eq_zero (Finset.mem_univ y) he)

theorem marginal (y : Y) (r : R) (b : B) :
    ∑ a, (if readout D y r a = b then joint D r a else 0) = (D y).K.prob r b := by
  classical
  rw [← strategyWeight_marginal (fun t => (D t).K.prob r) (fun t => (D t).K.total r) y b]
  unfold wm
  apply Finset.sum_congr rfl
  intro a _
  change _ = @ite ℝ (a y = b) (Classical.propDecidable _) (joint D r a) 0
  by_cases h : joint D r a = 0 <;> by_cases he : a y = b <;> simp [readout,h,he]

variable {l : ℕ} (E : Fin l ≃ R × (Y → B))

def spread (f : R → ℝ) (u : Fin l) := f (E u).1 * joint D (E u).1 (E u).2

theorem spread_total (f : R → ℝ) : ∑ u, spread D E f u = ∑ r, f r := by
  unfold spread
  rw [E.sum_comp (fun p => f p.1 * joint D p.1 p.2),Fintype.sum_prod_type]
  simp only [← Finset.mul_sum,total,mul_one]

def transport (hw : ∀ r, 0 ≤ w r) (ht : ∑ r, w r = 1) : Transport N (Fin l) where
  mass := spread D E w
  nonneg := fun u => mul_nonneg (hw _) (nonnegative D _ _)
  total := (spread_total D E w).trans ht
  label := fun y u => readout D y (E u).1 (E u).2
  sends := by
    intro y b
    unfold spread
    rw [E.sum_comp (fun p => if readout D y p.1 p.2 = b then w p.1 * joint D p.1 p.2 else 0),
      Fintype.sum_prod_type,← (D y).sends]
    apply Finset.sum_congr rfl
    intro r _
    rw [← marginal D y r b,Finset.mul_sum]
    simp only [mul_ite,mul_zero]

end Coupling
end
end SingleCopyGisin.Svetlichny
