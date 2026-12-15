module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic

@[expose] public section

namespace SingleCopyGisin.HighRank
open scoped ComplexConjugate
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E]

noncomputable def unitRay (s : E) : E := ((‖s‖ : ℂ)⁻¹) • s

theorem unitRay_norm {s : E} (hs : s ≠ 0) : ‖unitRay s‖ = 1 := by
  simp [unitRay, norm_smul, norm_inv, hs]

theorem inner_unitRay_left (s y : E) :
    ⟪unitRay s,y⟫_ℂ = (star ((‖s‖ : ℂ)⁻¹)) * ⟪s,y⟫_ℂ := inner_smul_left _ _ _

theorem inner_unitRay_right (s y : E) :
    ⟪s,unitRay y⟫_ℂ = ((‖y‖ : ℂ)⁻¹) * ⟪s,y⟫_ℂ := inner_smul_right _ _ _

noncomputable def rest (z s : E) : E := s - ⟪z,s⟫_ℂ • z

theorem inner_rest_zero {z : E} (hz : ‖z‖ = 1) (s : E) :
    ⟪z,rest z s⟫_ℂ = 0 := by
  simp [rest, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hz]

theorem inner_rest_rest {z s y : E} (hz : ‖z‖ = 1) :
    ⟪rest z s, rest z y⟫_ℂ = ⟪s,y⟫_ℂ - ⟪s,z⟫_ℂ * ⟪z,y⟫_ℂ := by
  rw [rest, inner_sub_left, inner_smul_left, inner_rest_zero hz, mul_zero, sub_zero]
  rw [rest, inner_sub_right, inner_smul_right, mul_comm ⟪z,y⟫_ℂ]

/-- Complete the chosen outcome with the directions of the two orthogonal
residuals, discarding any zero residual. Every alternative has zero
overlap with at least one of the two original directions. -/
theorem exists_basis_zero_alternatives {z s y : E} (hz : ‖z‖ = 1)
    (hres : ⟪s,y⟫_ℂ = ⟪s,z⟫_ℂ * ⟪z,y⟫_ℂ) :
    ∃ (I : Finset E) (B : OrthonormalBasis I ℂ E) (i : I),
      B i = z ∧ ∀ j : I, j ≠ i → ⟪B j,s⟫_ℂ = 0 ∨ ⟪B j,y⟫_ℂ = 0 := by
  classical
  let s' := rest z s
  let y' := rest z y
  let T : Set E := {a | a = z ∨ (s' ≠ 0 ∧ a = unitRay s') ∨ (y' ≠ 0 ∧ a = unitRay y')}
  have zs : ⟪z,unitRay s'⟫_ℂ = 0 := by simp [inner_unitRay_right, s', inner_rest_zero hz]
  have zy : ⟪z,unitRay y'⟫_ℂ = 0 := by simp [inner_unitRay_right, y', inner_rest_zero hz]
  have sy : ⟪unitRay s',unitRay y'⟫_ℂ = 0 := by
    simp [inner_unitRay_left, inner_unitRay_right, s',y',inner_rest_rest hz,hres]
  have ho : Orthonormal ℂ ((↑) : T → E) := by
    rw [orthonormal_iff_ite]
    intro a b
    by_cases hab : a = b
    · subst b
      simp only [if_pos rfl]
      rw [inner_self_eq_norm_sq_to_K]
      have ha : ‖(a : E)‖ = 1 := by
        rcases a.property with h | ⟨hs,h⟩ | ⟨hy,h⟩
        · rwa [h]
        · rw [h]; exact unitRay_norm hs
        · rw [h]; exact unitRay_norm hy
      simp [ha]
    · simp only [if_neg hab]
      have hne : (a:E) ≠ (b:E) := fun h => hab (Subtype.ext h)
      rcases a.property with ha | ⟨_,ha⟩ | ⟨_,ha⟩ <;>
        rcases b.property with hb | ⟨_,hb⟩ | ⟨_,hb⟩ <;>
        rw [ha,hb] at hne ⊢
      all_goals first | exact (hne rfl).elim | exact zs | exact zy | exact sy |
        exact inner_eq_zero_symm.mp zs | exact inner_eq_zero_symm.mp zy |
        exact inner_eq_zero_symm.mp sy
  obtain ⟨I,B,hI,hB⟩ := ho.exists_orthonormalBasis_extension
  let i : I := ⟨z,hI (Or.inl rfl)⟩
  have hi : B i = z := congrFun hB i
  refine ⟨I,B,i,hi,fun j hj => ?_⟩
  have hjz : ⟪B j,z⟫_ℂ = 0 := by
    rw [← hi]
    simpa [hj] using (orthonormal_iff_ite.mp B.orthonormal j i)
  have aux (r : E) (hr : r ≠ 0 → unitRay r ∈ T) (hn : B j ≠ unitRay r) :
      ⟪B j,r⟫_ℂ = 0 := by
    by_cases hr0 : r = 0
    · simp [hr0]
    · let jr : I := ⟨unitRay r,hI (hr hr0)⟩
      have hjr : j ≠ jr := by
        intro h
        apply hn
        rw [h]; exact congrFun hB jr
      have hb : B jr = unitRay r := congrFun hB jr
      have H := orthonormal_iff_ite.mp B.orthonormal j jr
      simp only [if_neg hjr, hb, inner_unitRay_right] at H
      have hrN : ((‖r‖ : ℂ)⁻¹) ≠ 0 := by simp [hr0]
      exact (mul_eq_zero.mp H).resolve_left hrN
  have trans (r : E) (h : ⟪B j,rest z r⟫_ℂ = 0) : ⟪B j,r⟫_ℂ = 0 := by
    simpa [rest,inner_sub_right,inner_smul_right,hjz] using h
  by_cases hsj : B j = unitRay s'
  · by_cases hs0 : s' = 0
    · exact Or.inl (trans s (by rw [show rest z s = s' from rfl, hs0, inner_zero_right]))
    · right
      apply trans y
      rw [show rest z y = y' from rfl,hsj,inner_unitRay_left,show ⟪s',y'⟫_ℂ = 0 by
        simp [s',y',inner_rest_rest hz,hres],mul_zero]
  · exact Or.inl (trans s (aux s' (fun hs => Or.inr (Or.inl ⟨hs,rfl⟩)) hsj))

end SingleCopyGisin.HighRank
#print axioms SingleCopyGisin.HighRank.exists_basis_zero_alternatives

