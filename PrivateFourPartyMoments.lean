module

public import PrivateFourPartyLayers
public import PrivateFourPartyRouting

@[expose] public section

namespace SingleCopyGisin.Svetlichny.PrivateFourParty
open scoped BigOperators
noncomputable section
variable {X Y A B : Type} [Fintype A] [Fintype B]

/-- Conditional first moment, with the input response already normalized inside one cap. -/
def capMean (Q : Response Y B) (v : Y → B → Vec) (y : Y) : Vec :=
  fun i => ∑ b, Q.prob y b * v y b i

theorem capMean_kernel (Q : Response Y B) (v : Y → B → Vec) (t : Vec) (y : Y) :
    ∑ b, Q.prob y b * kernel t (v y b) = kernel t (capMean Q v y) := by
  unfold kernel dot capMean
  simp only [mul_add,mul_one,Finset.sum_add_distrib,Q.total]
  congr 1
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- A fixed disk's aggregate completed amplitude, after subtracting the
center of the cap, is independent of the measurement setting whenever the
cap's mean is setting-independent. The disk selector may depend on Alice's
setting and outcome but is held fixed as Bob varies his setting. -/
theorem assigned_disk_mean (Q : Response Y B) (v : Y → B → Vec)
    (M : X → Ensemble A) (choose : X → A → Bool)
    (z m : Vec) (hm : ∀ y, capMean Q v y = m) (disk : Bool) (x : X) (y : Y) :
    ∑ b, Q.prob y b * (∑ a, if choose x a = disk then
      (M x).p a * (kernel ((M x).t a) (v y b) - kernel ((M x).t a) z) else 0) =
    ∑ a, if choose x a = disk then
      (M x).p a * (kernel ((M x).t a) m - kernel ((M x).t a) z) else 0 := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : choose x a = disk
  · simp only [ha,ite_true,mul_left_comm (Q.prob _ _) ((M x).p _),← Finset.mul_sum,
      mul_sub,Finset.sum_sub_distrib,capMean_kernel,hm, ← Finset.sum_mul, Q.total,one_mul]
  · simp [ha]

/-- The two disk choices partition the outcomes. When the two expressions
for (A5) are added, the weighted sum of centered variations is zero by the
qubit POVM's zero Bloch mean. -/
theorem two_disk_centered_cancellation (M : X → Ensemble A) (choose : X → A → Bool)
    (x : X) (v z : Vec) :
    (∑ a, if choose x a = false then (M x).p a *
        (kernel ((M x).t a) v - kernel ((M x).t a) z) else 0) +
    (∑ a, if choose x a = true then (M x).p a *
        (kernel ((M x).t a) v - kernel ((M x).t a) z) else 0) = 0 := by
  rw [← Finset.sum_add_distrib]
  have h : ∀ a, (if choose x a = false then (M x).p a *
        (kernel ((M x).t a) v - kernel ((M x).t a) z) else 0) +
    (if choose x a = true then (M x).p a *
        (kernel ((M x).t a) v - kernel ((M x).t a) z) else 0) =
    (M x).p a * (kernel ((M x).t a) v - kernel ((M x).t a) z) := by
    intro a
    cases choose x a <;> simp
  simp_rw [h]
  simp only [mul_sub,Finset.sum_sub_distrib,mean_kernel,sub_self]

end
end SingleCopyGisin.Svetlichny.PrivateFourParty
