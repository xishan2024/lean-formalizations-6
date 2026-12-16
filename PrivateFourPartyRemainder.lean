module

public import PrivateFourPartySafe
public import PrivateFourPartyWindows

@[expose] public section

namespace SingleCopyGisin.Svetlichny.PrivateFourParty
open scoped BigOperators
noncomputable section
variable {X Y A B I : Type} [Fintype A] [Fintype B] [Fintype I]

/-- The algebraic final check for a cap. Outside the guaranteed positive
part of the Born kernel, corrective outcomes do not arrive. Inside that
part, the width estimate bounds the entire charge by its available mass. -/
theorem remainder_nonnegative_of_safe_leakage
    (p k main leakage floor budget₀ budget₁ : ℝ)
    (hp : 0 ≤ p) (hmain : main ≤ p*k) (hmain₀ : main ≤ p*budget₀)
    (hleak₀ : leakage ≤ p*budget₁) (hzero : k < floor → leakage = 0)
    (hbudget : budget₀+budget₁ ≤ floor) :
    0 ≤ p*k-main-leakage := by
  by_cases hk : k < floor
  · rw [hzero hk,sub_zero]
    exact sub_nonneg.mpr hmain
  · have ht := mul_le_mul_of_nonneg_left (hbudget.trans (le_of_not_gt hk)) hp
    linarith

/-- A common cap label; its residual Alice mass is required to be independent
of both settings, while Bob may output any response within the cap. -/
theorem cap_response_cone (Q : Response Y B) (R : X → A → ℝ) (w : ℝ)
    (hn : ∀ x a, 0 ≤ R x a) (hw : 0 ≤ w) (ht : ∀ x, ∑ a, R x a = w) :
    InCone (fun x y a b => R x a * Q.prob y b) := by
  rcases hw.eq_or_lt with h | h
  · have hz (x : X) (a : A) : R x a = 0 :=
      le_antisymm ((Finset.single_le_sum (fun i _ => hn x i) (Finset.mem_univ a)).trans
        ((ht x).trans h.symm).le) (hn x a)
    have he : (fun x y a b => R x a * Q.prob y b) = (0 : Table X Y A B) := by
      funext x y a b
      simp [hz]
    rw [he]
    exact cone_zero
  have hP := cone_product (fun x a => R x a/w) (fun y b => w*Q.prob y b)
    (fun x a => div_nonneg (hn x a) h.le)
    (fun x => by rw [← Finset.sum_div,ht x,div_self h.ne'])
    (fun y b => mul_nonneg h.le (Q.nonneg y b))
    h.le (fun y => by rw [← Finset.mul_sum, Q.total,mul_one])
  convert hP using 1
  funext x y a b
  field_simp

/-- After the routed layers are subtracted, an exact setting-independent
nonnegative cap remainder completes a local model for the target table. -/
theorem local_of_cap_remainder (P L : Table X Y A B)
    (Q : I → Response Y B) (R : I → X → A → ℝ) (w : I → ℝ)
    (hL : InCone L)
    (hR : ∀ i x a, 0 ≤ R i x a) (hw : ∀ i, 0 ≤ w i)
    (ht : ∀ i x, ∑ a, R i x a = w i)
    (he : ∀ x y a b, P x y a b = L x y a b + ∑ i, R i x a * (Q i).prob y b)
    (x₀ : X) (y₀ : Y) (hP : ∑ a, ∑ b, P x₀ y₀ a b = 1) :
    Local P := by
  let Z : I → Table X Y A B := fun i x y a b => R i x a * (Q i).prob y b
  have hZ : InCone (∑ i, Z i) :=
    cone_sum _ _ fun i _ => cap_response_cone (Q i) (R i) (w i) (hR i) (hw i) (ht i)
  have heq : P = L + ∑ i, Z i := by
    funext x y a b
    simpa only [Pi.add_apply,Z,Finset.sum_apply] using he x y a b
  exact (heq ▸ hL.add hZ : InCone P).local_of_total x₀ y₀ hP

end
end SingleCopyGisin.Svetlichny.PrivateFourParty
