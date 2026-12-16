module

public import PrivateFourPartyMoments
public import SvetlichnyCaps

@[expose] public section

namespace SingleCopyGisin.Svetlichny.PrivateFourParty
open scoped BigOperators
noncomputable section
variable {X A : Type} [Fintype A]

/-- Conditioning on the cap-center outcomes for which the Born kernel is at
least one half. The mean is one and the pointwise bound is two. -/
def lowerSafeMass (M : Ensemble A) (z : Vec) (a : A) : ℝ :=
  if 1/2 ≤ kernel (M.t a) z then M.p a else 0

theorem lowerSafeMass_bound (M : Ensemble A) (z : Vec) (hz : dot z z = 1) :
    1/3 ≤ ∑ a, lowerSafeMass M z a := by
  have hg (a : A) : M.p a * kernel (M.t a) z ≤ M.p a/2 + 3/2*lowerSafeMass M z a := by
    unfold lowerSafeMass
    split
    · have h : kernel (M.t a) z ≤ 2 := by
        unfold kernel
        linarith [dot_le_one _ _ (M.unit a) hz]
      nlinarith [mul_le_mul_of_nonneg_left h (M.nonneg a)]
    · rename_i h
      have hh : kernel (M.t a) z ≤ 1/2 := le_of_not_ge h
      nlinarith [mul_le_mul_of_nonneg_left hh (M.nonneg a)]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun a _ => hg a
  rw [mean_kernel,Finset.sum_add_distrib,← Finset.sum_div,M.total,← Finset.mul_sum] at hs
  linarith

def capSafeResponse (M : X → Ensemble A) (z : Vec) (hz : dot z z = 1) : Response X A where
  prob x a := lowerSafeMass (M x) z a / ∑ c, lowerSafeMass (M x) z c
  nonneg x a := by
    have h := lowerSafeMass_bound (M x) z hz
    apply div_nonneg _ (by linarith)
    unfold lowerSafeMass
    split
    · exact (M x).nonneg a
    · rfl
  total x := by
    have h := lowerSafeMass_bound (M x) z hz
    rw [← Finset.sum_div,div_self (by linarith)]

theorem capSafeResponse_bound (M : X → Ensemble A) (z : Vec) (hz : dot z z = 1)
    (x : X) (a : A) : (capSafeResponse M z hz).prob x a ≤ 3*(M x).p a := by
  have h := lowerSafeMass_bound (M x) z hz
  have hle : lowerSafeMass (M x) z a ≤ (M x).p a := by
    unfold lowerSafeMass
    split
    · rfl
    · exact (M x).nonneg a
  change lowerSafeMass (M x) z a / _ ≤ _
  have hpos : 0 < ∑ c, lowerSafeMass (M x) z c := by linarith
  apply (div_le_iff₀ hpos).2
  nlinarith [mul_nonneg (sub_nonneg.mpr h) ((M x).nonneg a)]

theorem capSafeResponse_support (M : X → Ensemble A) (z : Vec) (hz : dot z z = 1)
    (x : X) (a : A) (ha : (capSafeResponse M z hz).prob x a ≠ 0) :
    1/2 ≤ kernel ((M x).t a) z := by
  by_contra h
  apply ha
  simp only [capSafeResponse,lowerSafeMass,ite_eq_right h,zero_div]

/-- If the chosen disk center is farther from −t than the other center,
separation of the two centers gives a quantitative positive Born kernel
at the chosen center. -/
theorem farther_disk_center (t z w : Vec)
    (ht : dot t t = 1) (hz : dot z z = 1) (hw : dot w w = 1)
    (hdisk : kernel t w ≤ kernel t z) :
    distSq z w / 8 ≤ kernel t z := by
  rw [kernel_eq t w ht hw,kernel_eq t z ht hz] at *
  have h0 : 0 ≤ ∑ i, ((t i + z i) + (t i + w i))^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  simp only [distSq,Fin.sum_univ_three] at *
  linarith

end
end SingleCopyGisin.Svetlichny.PrivateFourParty
