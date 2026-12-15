module

public import RankBasisBridge
public import RankSchmidt

@[expose] public section

namespace SingleCopyGisin
open scoped BigOperators InnerProductSpace ComplexConjugate
open HighRank Filter

variable {n : ℕ} {d : Fin n → ℕ}

noncomputable def contractionInner (ψ : PureState d) (i : Fin n)
    (u v : Fin (d i) → ℂ) : ℂ :=
  ∑ b : RWord d i, star (rankContract ψ i (fun k => star (u k)) b) *
    rankContract ψ i (fun k => star (v k)) b

theorem contractionInner_schmidt (ψ : PureState d) (i : Fin n)
    (p : Fin (d i) → ℝ)
    (hp : ∀ k l, onePartyGram ψ i k l = if k = l then (p k : ℂ) else 0)
    (u v : Fin (d i) → ℂ) :
    contractionInner ψ i u v = ambientDiagInner p v u :=
  physical_contractions_inner_of_schmidt ψ i p hp u v

/-- The three basis settings used in the singleton-cut exclusion, already
converted to the native Born amplitude definitions. -/
theorem actual_high_rank_projection_settings (ψ : PureState d) (hψ : Genuine ψ)
    (i : Fin n) (p : Fin (d i) → ℝ)
    (hp : ∀ k l, onePartyGram ψ i k l = if k = l then (p k : ℂ) else 0)
    (i₀ i₁ i₂ : Fin (d i)) (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (hp₀ : 0 < p i₀) (hp₁ : 0 < p i₁) (hp₂ : 0 < p i₂) :
    ∃ (U V W : Basis (d i)) (a b c : Fin (d i)),
      rankContractGenuine ψ i (fun j => star (U.coef j a)) ∧
      contractionInner ψ i (fun j => W.coef j c) (fun j => V.coef j b) = 0 ∧
      (∀ q ≠ b, contractionInner ψ i (unitCoord i₀) (fun j => V.coef j q) = 0 ∨
        contractionInner ψ i (fun j => U.coef j a) (fun j => V.coef j q) = 0) ∧
      (∀ q ≠ c, contractionInner ψ i (unitCoord i₀) (fun j => W.coef j q) = 0 ∨
        contractionInner ψ i (fun j => U.coef j a) (fun j => W.coef j q) = 0) := by
  classical
  let E := EuclideanSpace ℂ (Fin (d i))
  let P (x : Fin (d i) → ℂ) :=
    x ≠ 0 ∧ ∃ (S T : Finset E) (B : OrthonormalBasis S ℂ E) (C : OrthonormalBasis T ℂ E) (b : S) (c : T),
      ambientDiagInner p (B b) (C c) = 0 ∧
      (∀ j : S, j ≠ b → ⟪B j,ec (diagonal p (unitCoord i₀))⟫_ℂ = 0 ∨
        ⟪B j,ec (diagonal p x)⟫_ℂ = 0) ∧
      (∀ j : T, j ≠ c → ⟪C j,ec (diagonal p (unitCoord i₀))⟫_ℂ = 0 ∨
        ⟪C j,ec (diagonal p x)⟫_ℂ = 0)
  let x₀ := embed i₀ i₁ i₂ e1
  have hcenter : x₀ ≠ 0 := by
    intro h
    have H := congrFun h i₁
    simp [x₀,embed,e1,h01.symm] at H
  have hP : ∀ᶠ x in nhds x₀, P x := by
    have hn : ∀ᶠ x in nhds x₀, x ≠ 0 := isOpen_ne.mem_nhds hcenter
    filter_upwards [hn,actual_high_rank_bases_neighborhood p i₀ i₁ i₂ h01 h02 h12 hp₀ hp₁ hp₂] with x h₁ h₂
    exact ⟨h₁,h₂⟩
  obtain ⟨x,U,a,hPx,hUa,hgood⟩ := exists_actual_genuine_measurement ψ hψ i x₀ hP
    (fun _ h => h.1)
  obtain ⟨_,S,T,B,C,b,c,hBC,hB,hC⟩ := hPx
  obtain ⟨V,eV,heV⟩ := basisOfFiniteOrthonormal B
  obtain ⟨W,eW,heW⟩ := basisOfFiniteOrthonormal C
  refine ⟨U,V,W,a,eV b,eW c,hgood,?_,?_,?_⟩
  · rw [contractionInner_schmidt ψ i p hp]
    simpa only [heV,heW] using hBC
  · intro q hq
    obtain ⟨j,rfl⟩ := eV.surjective q
    have hj : j ≠ b := fun h => hq (h ▸ rfl)
    rcases hB j hj with H | H
    · left
      rw [contractionInner_schmidt ψ i p hp]
      simp_rw [heV]
      exact (innerDiag_ec p _ _).symm.trans H
    · right
      rw [contractionInner_schmidt ψ i p hp]
      simp_rw [heV,hUa]
      change ambientDiagInner p (B j) (fun k => ((‖ec x‖ : ℂ)⁻¹)*x k) = _
      have aux (v : Fin (d i) → ℂ) (s : ℂ) :
          ambientDiagInner p v (fun k => s*x k) = s*ambientDiagInner p v x := by
        simp only [ambientDiagInner,Finset.mul_sum]
        apply Finset.sum_congr rfl; intro k _; ring
      change ⟪ec (B j),ec (diagonal p x)⟫_ℂ = 0 at H
      rw [aux, ← innerDiag_ec, H, mul_zero]
  · intro q hq
    obtain ⟨j,rfl⟩ := eW.surjective q
    have hj : j ≠ c := fun h => hq (h ▸ rfl)
    rcases hC j hj with H | H
    · left
      rw [contractionInner_schmidt ψ i p hp]
      simp_rw [heW]
      exact (innerDiag_ec p _ _).symm.trans H
    · right
      rw [contractionInner_schmidt ψ i p hp]
      simp_rw [heW,hUa]
      change ambientDiagInner p (C j) (fun k => ((‖ec x‖ : ℂ)⁻¹)*x k) = _
      have aux (v : Fin (d i) → ℂ) (s : ℂ) :
          ambientDiagInner p v (fun k => s*x k) = s*ambientDiagInner p v x := by
        simp only [ambientDiagInner,Finset.mul_sum]
        apply Finset.sum_congr rfl; intro k _; ring
      change ⟪ec (C j),ec (diagonal p x)⟫_ℂ = 0 at H
      rw [aux, ← innerDiag_ec, H, mul_zero]

end SingleCopyGisin
#print axioms SingleCopyGisin.actual_high_rank_projection_settings
