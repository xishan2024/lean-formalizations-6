module

public import RankGeometric
public import RankBorn

@[expose] public section

namespace SingleCopyGisin
open scoped BigOperators InnerProductSpace ComplexConjugate
open Filter HighRank
variable {n : ℕ} {d : Fin n → ℕ}

noncomputable def basisOfOrthonormal {k : ℕ}
    (B : OrthonormalBasis (Fin k) ℂ (EuclideanSpace ℂ (Fin k))) : Basis k where
  coef z a := B a z
  inner a b := by
    rw [← inner_ec]
    exact orthonormal_iff_ite.mp B.orthonormal a b

noncomputable def basisOfFiniteOrthonormal {k : ℕ} {I : Type} [Fintype I]
    (B : OrthonormalBasis I ℂ (EuclideanSpace ℂ (Fin k))) :
    ∃ U : Basis k, ∃ e : I ≃ Fin k, ∀ j z, U.coef z (e j) = B j z := by
  classical
  let e : I ≃ Fin k := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, ← Module.finrank_eq_card_basis B.toBasis]
    exact finrank_euclideanSpace_fin)
  refine ⟨basisOfOrthonormal (B.reindex e),e,fun j z => ?_⟩
  simp [basisOfOrthonormal, OrthonormalBasis.reindex_apply]

theorem exists_basis_of_nonzero_ray {k : ℕ} (z : Fin k → ℂ) (hz : z ≠ 0) :
    ∃ (U : Basis k) (a : Fin k), ∀ j, U.coef j a = unitRay (ec z) j := by
  have hn := unitRay_norm (ec_ne_zero hz)
  obtain ⟨I,B,b,hb,_⟩ := exists_basis_zero_alternatives hn (s := 0) (y := 0) (by simp)
  obtain ⟨U,e,hU⟩ := basisOfFiniteOrthonormal B
  exact ⟨U,e b,fun j => (hU b j).trans (congrArg (fun v : EuclideanSpace ℂ (Fin k) => v j) hb)⟩

theorem rankContractGenuine_scale (ψ : PureState d) (i : Fin n) (u : Fin (d i) → ℂ)
    (c : ℂ) (hc : c ≠ 0) (h : rankContractGenuine ψ i u) :
    rankContractGenuine ψ i (fun j => c * u j) := by
  intro S hs
  obtain ⟨a,b,hab⟩ := hs
  refine h S ⟨fun z => a z/c,b,fun z => ?_⟩
  have H := hab z
  have hs' : rankContract ψ i (fun j => c * u j) z = c * rankContract ψ i u z := by
    simp_rw [rankContract,mul_assoc,Finset.mul_sum]
  rw [hs'] at H
  change rankContract ψ i u z = a (restrict S.val z) / c * b (restrict S.valᶜ z)
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff hc).mpr
  rw [mul_comm]
  exact H

theorem exists_actual_genuine_measurement (ψ : PureState d) (hψ : Genuine ψ) (i : Fin n)
    (x₀ : Fin (d i) → ℂ) {P : (Fin (d i) → ℂ) → Prop}
    (hP : ∀ᶠ x in nhds x₀, P x) (h0 : ∀ x, P x → x ≠ 0) :
    ∃ (x : Fin (d i) → ℂ) (U : Basis (d i)) (a : Fin (d i)), P x ∧
      (∀ j, U.coef j a = unitRay (ec x) j) ∧
      rankContractGenuine ψ i (fun j => star (U.coef j a)) := by
  let c (x : Fin (d i) → ℂ) : Fin (d i) → ℂ := fun j => star (x j)
  have hc : Continuous c := continuous_pi fun j => (continuous_apply j).star
  have hc₂ (x : Fin (d i) → ℂ) : c (c x) = x := by
    funext j
    simp [c]
  have ht : Tendsto c (nhds (c x₀)) (nhds x₀) := by
    have H : Tendsto c (nhds (c x₀)) (nhds (c (c x₀))) := hc.continuousAt
    rwa [hc₂] at H
  obtain ⟨u,hu,hPu⟩ := exists_genuine_contraction_in_eventually ψ hψ i (c x₀) (ht.eventually hP)
  let x := c u
  change P x at hPu
  have h0x := h0 x hPu
  obtain ⟨U,a,hUa⟩ := exists_basis_of_nonzero_ray x h0x
  refine ⟨x,U,a,hPu,hUa,?_⟩
  have hre (j : Fin (d i)) : star (U.coef j a) =
      star ((‖ec x‖ : ℂ)⁻¹) * u j := by
    rw [hUa]
    change star (((‖ec x‖ : ℂ)⁻¹) * (x j)) = _
    simp [star_mul, x, c]
    ring
  simp_rw [hre]
  exact rankContractGenuine_scale ψ i u _ (by simp [ec_ne_zero h0x]) hu

end SingleCopyGisin
#print axioms SingleCopyGisin.exists_actual_genuine_measurement
