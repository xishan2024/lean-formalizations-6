module

public import SvetlichnyThreshold
public import PrivateFourPartyHinge

@[expose] public section

namespace SingleCopyGisin.Svetlichny.PrivateFourParty
open scoped BigOperators Interval
open Set MeasureTheory
noncomputable section

theorem unit_component_le (t : Vec) (ht : dot t t = 1) (i : Fin 3) : |t i| ≤ 1 := by
  have h : t i * t i ≤ dot t t :=
    Finset.single_le_sum (f := fun j => t j * t j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
  rw [ht] at h
  rw [abs_le]
  constructor <;> nlinarith

/-- (A4) for the three coordinate directions and both signs, not a quadrature approximation. -/
theorem manuscript_A4 (t v : Vec) (ht : dot t t = 1) (hv : dot v v = 1) :
    kernel t v = ∑ i : Fin 3,
      (2*(∫ s in (-1 : ℝ)..1, hinge (t i) s * gate (v i) s) +
       2*(∫ s in (-1 : ℝ)..1, hinge (-t i) s * gate (-v i) s)) := by
  rw [kernel_signed t v ht hv]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨ht₀,ht₁⟩ := abs_le.mp (unit_component_le t ht i)
  obtain ⟨hv₀,hv₁⟩ := abs_le.mp (unit_component_le v hv i)
  rw [integral_gate_hinge _ _ ht₁ hv₀ hv₁,
      integral_gate_hinge _ _ (by linarith : -t i ≤ 1) (by linarith : -1 ≤ -v i) (by linarith : -v i ≤ 1)]
  unfold halfSq
  rw [show -(t i + v i) = -t i + -v i by ring]
  ring

end
end SingleCopyGisin.Svetlichny.PrivateFourParty
