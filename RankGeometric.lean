module

public import HighRankScalar
public import RankProjection

@[expose] public section

namespace SingleCopyGisin.HighRank
open scoped BigOperators InnerProductSpace ComplexConjugate
open Filter

variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable abbrev ec (x : I → ℂ) : EuclideanSpace ℂ I := (WithLp.equiv 2 _).symm x
noncomputable def diagonal (p : I → ℝ) (u : I → ℂ) : I → ℂ := fun i => (p i : ℂ)*u i
def unitCoord (i : I) : I → ℂ := fun j => if j = i then 1 else 0

theorem inner_ec (x y : I → ℂ) :
    ⟪ec x, ec y⟫_ℂ = ∑ i, star (x i) * y i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

theorem ec_ne_zero {z : I → ℂ} (hz : z ≠ 0) : ec z ≠ 0 := by
  intro h
  exact hz (congrArg (fun v : EuclideanSpace ℂ I => WithLp.ofLp v) h)

theorem innerDiag_ec (p : I → ℝ) (x y : I → ℂ) :
    ⟪ec x,ec (diagonal p y)⟫_ℂ = ambientDiagInner p x y := inner_ec x _

theorem inner_unitCoord_diagonal (p : I → ℝ) (x : I → ℂ) (i : I) :
    ⟪ec (diagonal p (unitCoord i)),ec (diagonal p x)⟫_ℂ = (p i : ℂ) * ((p i : ℂ)*x i) := by
  rw [inner_ec, Finset.sum_eq_single i]
  · simp [diagonal,unitCoord]
  · intro j _ hji
    simp [diagonal,unitCoord,hji]
  · simp

theorem unitCoord_unitRay (p : I → ℝ) (z : I → ℂ) (i : I) :
    ⟪ec (diagonal p (unitCoord i)),unitRay (ec z)⟫_ℂ =
      ((‖ec z‖ : ℂ)⁻¹) * ((p i : ℂ)*z i) := by
  rw [inner_unitRay_right,inner_ec,Finset.sum_eq_single i]
  · simp [diagonal,unitCoord]
  · intro j _ hji
    simp [diagonal,unitCoord,hji]
  · simp

theorem euclidean_normSq (z : I → ℂ) :
    (‖ec z‖ : ℂ)^2 = (↑(∑ i, Complex.normSq (z i)) : ℂ) := by
  calc
    _ = ⟪ec z, ec z⟫_ℂ := (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (ec z)).symm
    _ = _ := by
      rw [inner_ec, Complex.ofReal_sum]
      simp only [Complex.normSq_eq_conj_mul_self,← Complex.star_def]

theorem residual_zero_of_projection (p : I → ℝ) (i : I) (x z : I → ℂ)
    (hz : z ≠ 0)
    (he : (p i : ℂ)*x i = z i * ambientDiagInner p z x / (↑(∑ j, Complex.normSq (z j)) : ℂ)) :
    ⟪ec (diagonal p (unitCoord i)),ec (diagonal p x)⟫_ℂ =
      ⟪ec (diagonal p (unitCoord i)),unitRay (ec z)⟫_ℂ *
      ⟪unitRay (ec z),ec (diagonal p x)⟫_ℂ := by
  rw [inner_unitCoord_diagonal,unitCoord_unitRay,inner_unitRay_left,innerDiag_ec,← euclidean_normSq] at *
  have hn : (‖ec z‖ : ℂ) ≠ 0 := by simp [ec_ne_zero hz]
  simp only [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [he]
  field_simp [hn]

/-- The arbitrary-dimensional projective settings around the second Schmidt
direction, expressed in fixed finite physical coordinates. -/
theorem actual_high_rank_bases_neighborhood (p : I → ℝ) (i₀ i₁ i₂ : I)
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (hp : 0 < p i₀) (hq : 0 < p i₁) (hr : 0 < p i₂) :
    ∀ᶠ x in nhds (embed i₀ i₁ i₂ e1),
      ∃ (S T : Finset (EuclideanSpace ℂ I))
        (B : OrthonormalBasis S ℂ (EuclideanSpace ℂ I))
        (C : OrthonormalBasis T ℂ (EuclideanSpace ℂ I)) (b : S) (c : T),
          ambientDiagInner p (B b) (C c) = 0 ∧
          (∀ j : S, j ≠ b →
            ⟪B j,ec (diagonal p (unitCoord i₀))⟫_ℂ = 0 ∨
              ⟪B j,ec (diagonal p x)⟫_ℂ = 0) ∧
          (∀ j : T, j ≠ c →
            ⟪C j,ec (diagonal p (unitCoord i₀))⟫_ℂ = 0 ∨
              ⟪C j,ec (diagonal p x)⟫_ℂ = 0) := by
  filter_upwards [projected_orthogonal_pair_neighborhood p i₀ i₁ i₂ h01 h02 h12 hp hq hr] with x hx
  obtain ⟨z,w,hz,hw,hzP,hwP,hzw⟩ := hx
  obtain ⟨S,B,b,hb,hB⟩ := exists_basis_zero_alternatives (unitRay_norm (ec_ne_zero hz))
    (residual_zero_of_projection p i₀ x z hz hzP)
  obtain ⟨T,C,c,hc,hC⟩ := exists_basis_zero_alternatives (unitRay_norm (ec_ne_zero hw))
    (residual_zero_of_projection p i₀ x w hw hwP)
  refine ⟨S,T,B,C,b,c,?_,hB,hC⟩
  rw [hb,hc]
  simp only [ambientDiagInner,unitRay]
  change (∑ i, star (((‖ec z‖ : ℂ)⁻¹) * z i) *
    ((p i : ℂ) * (((‖ec w‖ : ℂ)⁻¹) * w i))) = 0
  unfold ambientDiagInner at hzw
  have hfact (i : I) : star (((‖ec z‖ : ℂ)⁻¹) * z i) *
      ((p i : ℂ) * (((‖ec w‖ : ℂ)⁻¹) * w i)) =
      (star ((‖ec z‖ : ℂ)⁻¹) * ((‖ec w‖ : ℂ)⁻¹)) *
      (star (z i) * ((p i : ℂ) * w i)) := by rw [star_mul]; ring
  simp_rw [hfact,← Finset.mul_sum,hzw,mul_zero]

end SingleCopyGisin.HighRank
#print axioms SingleCopyGisin.HighRank.actual_high_rank_bases_neighborhood

