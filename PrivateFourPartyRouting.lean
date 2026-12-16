module

public import SvetlichnyCompletion

@[expose] public section

namespace SingleCopyGisin.Svetlichny.PrivateFourParty
open scoped BigOperators
noncomputable section
variable {X Y A B : Type} [Fintype A] [Fintype B]

/-- At a fixed coordinate, threshold, cap and routing disc, the two labels
use identical Bob draws. A mismatched draw is replaced from that disc. -/
def routedRight (Q U : Response Y B) (G : Y → B → Bool) (label : Bool) :
    Response Y B where
  prob y b :=
    (if G y b = label then Q.prob y b else 0) +
      (∑ c, if G y c = label then 0 else Q.prob y c) * U.prob y b
  nonneg y b := by
    apply add_nonneg
    · split <;> first | exact Q.nonneg y b | exact le_rfl
    · exact mul_nonneg (Finset.sum_nonneg (fun _ _ => by split <;> first
         | exact le_rfl | exact Q.nonneg _ _)) (U.nonneg y b)
  total y := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, U.total, mul_one,
      ← Finset.sum_add_distrib]
    convert Q.total y using 1
    apply Finset.sum_congr rfl
    intro b _
    split <;> simp_all

def routedSlice (D : Response X A) (F : X → A → ℝ) (Q U : Response Y B)
    (G : Y → B → Bool) : Table X Y A B :=
  fun x y a b => D.prob x a * (routedRight Q U G false).prob y b +
    fill D F x a * (routedRight Q U G true).prob y b

theorem routedSlice_cone (D : Response X A) (F : X → A → ℝ) (Q U : Response Y B)
    (G : Y → B → Bool) (hF : ∀ x a, 0 ≤ F x a) (hFT : ∀ x, ∑ a, F x a ≤ 1) :
    InCone (routedSlice D F Q U G) := by
  exact (cone_product _ _ D.nonneg D.total (routedRight Q U G false).nonneg zero_le_one
     (routedRight Q U G false).total).add
      (cone_product _ _ (fill_nonneg D hF hFT) (fill_total D F)
        (routedRight Q U G true).nonneg zero_le_one (routedRight Q U G true).total)

def gateBit (g : Bool) : ℝ := if g = true then 1 else 0

def gateMean (Q : Response Y B) (G : Y → B → Bool) (y : Y) :=
  ∑ b, Q.prob y b * gateBit (G y b)

/-- Eq. (A5) is the coefficient of the original draw; the second summand
is exactly the coefficient of the alternative disk draw. -/
theorem manuscript_A5 (D : Response X A) (F : X → A → ℝ) (Q U : Response Y B)
    (G : Y → B → Bool) (x : X) (y : Y) (a : A) (b : B) :
    routedSlice D F Q U G x y a b =
    Q.prob y b *
      (F x a * gateBit (G y b) + D.prob x a * (1 - gateBit (G y b) * ∑ c, F x c))
      + U.prob y b *
        (D.prob x a * gateMean Q G y + fill D F x a * (1 - gateMean Q G y)) := by
  have h₀ : (∑ c, if G y c = false then 0 else Q.prob y c) = gateMean Q G y := by
    apply Finset.sum_congr rfl
    intro c _
    cases G y c <;> simp [gateBit]
  have h₁ : (∑ c, if G y c = true then 0 else Q.prob y c) = 1 - gateMean Q G y := by
    rw [← Q.total y, gateMean, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro c _
    cases G y c <;> simp [gateBit]
  simp only [routedSlice,routedRight,h₀,h₁]
  cases G y b <;> simp [gateBit,fill] <;> ring

/-- Both labels total exactly two copies of the routed cap mass; their
contributions can therefore be weighted by the common setting-independent
cap weight and the common integration measure. -/
theorem routedSlice_total (D : Response X A) (F : X → A → ℝ) (Q U : Response Y B)
    (G : Y → B → Bool) (x : X) (y : Y) :
    ∑ a, ∑ b, routedSlice D F Q U G x y a b = 2 := by
  simp only [routedSlice,Finset.sum_add_distrib,← Finset.mul_sum,
    (routedRight Q U G false).total,(routedRight Q U G true).total,mul_one,
    D.total,fill_total]
  norm_num

end
end SingleCopyGisin.Svetlichny.PrivateFourParty
