module

public import RankTwoPositive

@[expose] public section

namespace SingleCopyGisin
open HighRank
open scoped BigOperators

theorem bipartite_cut_is_singleton (c : Cut (Fin 2)) :
    c.val = {0} ∨ c.valᶜ = {0} := by
  classical
  by_cases h₀ : (0 : Fin 2) ∈ c.val
  · left
    have h₁ : (1 : Fin 2) ∉ c.val := by
      intro h
      apply c.property.2
      apply Finset.eq_univ_of_forall
      intro j
      fin_cases j
      · exact h₀
      · exact h
    ext j
    fin_cases j <;> simp [h₀,h₁]
  · right
    have h₁ : (1 : Fin 2) ∈ c.val := by
      obtain ⟨j,hj⟩ := c.property.1
      fin_cases j
      · exact (h₀ hj).elim
      · exact hj
    ext j
    fin_cases j <;> simp [h₀,h₁]

theorem schmidtEndpoint_mass {k : ℕ} (p : Fin k → ℝ) (j : Fin k) :
    schmidtMass p (schmidtEndpoint j).ray = p j := by
  classical
  unfold schmidtMass
  rw [Finset.sum_eq_single j]
  · simp [schmidtEndpoint,ProjectiveOutcome.ray,computationalBasis,unitCoord]
  · intro x _ hx
    simp [schmidtEndpoint,ProjectiveOutcome.ray,computationalBasis,unitCoord,hx]
  · simp

theorem joined_born_marginal {n m : ℕ} {d : Fin n → ℕ} (ψ : PureState d) (i : Fin n)
    (e : Fin m ≃ Apart i) {X : Fin n → Type} (U : ∀ j, X j → Basis (d j))
    (s : X i) (b : Fin (d i)) (x : Config (fun j : Apart i => X j.val))
    (h : 0 < contractionWeight ψ i (fun k => star ((U i s).coef k b))) :
    (∑ a : RWord d i, born ψ (fun j => U j (joinAt i s x j)) (joinAt i b a)) =
      contractionWeight ψ i (fun k => star ((U i s).coef k b)) := by
  simp_rw [joined_born_eq_conditioned ψ i e U s b x _ h]
  rw [← Finset.mul_sum]
  change contractionWeight ψ i (fun k => star ((U i s).coef k b)) *
    (∑ a : RWord d i, born (normalizedContraction ψ i e (fun k => star ((U i s).coef k b)) h)
      (fun j => U (e j).val (x (e j))) ((restWordEquiv e d).symm a)) = _
  rw [(restWordEquiv e d).symm.sum_comp,born_sum_eq_one_rank,mul_one]

/-- This is the two-party base case via the same physical finite
projective chains used in higher rank. Since every proper cut is the one
singleton cut, a positive Born marginal cannot have arbitrarily small
singleton weight. -/
theorem bipartite_schmidt_projective_witness {d : Fin 2 → ℕ} (ψ : PureState d)
    (p : Fin (d 0) → ℝ)
    (hp : ∀ k l, onePartyGram ψ 0 k l = if k = l then (p k : ℂ) else 0)
    (a b : Fin (d 0)) (hab : a ≠ b) (hpb : 0 < p b) (hpa : p b ≤ p a) :
    HasFiniteNS2Witness ψ := by
  classical
  by_contra hn
  let ε := p b / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨T,hT⟩ := eq7_finite_chain_tests p a b hab hpb hpa ε hε
  have hTests : ∀ {L : Type} [Fintype L] (w : L → ℝ) (_ : ∀ l, 0 ≤ w l)
      (A : L → Basis (d 0) → Fin (d 0)),
      (∀ t ∈ T, wm w (fun l => A l t.1.1 = t.1.2 ∧ A l t.2.1 = t.2.2) ≤
        ‖contractionInner ψ 0 t.1.ray t.2.ray‖^2 /
          contractionWeight ψ 0 (fun j => star (t.1.ray j))) →
      wm w (fun l => A l (computationalBasis (d 0)) = b) ≤ ε := by
    intro L _ w hw A hA
    refine hT w hw A fun t ht => ?_
    simpa only [contractionInner_schmidt ψ 0 p hp,schmidtMass_actual ψ 0 p hp,overlapRatio] using hA t ht
  have hMass : contractionWeight ψ 0 (fun j => star ((computationalBasis (d 0)).coef j b)) = p b := by
    rw [schmidtMass_actual ψ 0 p hp]
    exact schmidtEndpoint_mass p b
  have hPos : 0 < contractionWeight ψ 0 (fun j => star ((computationalBasis (d 0)).coef j b)) :=
    hMass.symm ▸ hpb
  obtain ⟨aRef,ha⟩ : ∃ z : RWord d 0,
      rankContract ψ 0 (fun j => star ((computationalBasis (d 0)).coef j b)) z ≠ 0 := by
    by_contra! H
    have hh : contractionWeight ψ 0 (fun j => star ((computationalBasis (d 0)).coef j b)) = 0 :=
      by
        unfold contractionWeight
        exact Finset.sum_eq_zero fun z _ => by rw [H]; simp
    exact hPos.ne' hh
  let e : Fin 1 ≃ Apart (0 : Fin 2) := otherFin (0 : Fin 2)
  let pref (j : Fin 2) : Finset (Basis (d j)) := {computationalBasis (d j)}
  let defx (j : Fin 2) : {v : Basis (d j) // v ∈ pref j} := ⟨_,Finset.mem_singleton_self _⟩
  obtain ⟨S,hS,u,hu,xRef,M,hM⟩ := exists_common_menu_small_singleton ψ hn 0 e
    pref defx aRef (computationalBasis _) b (Finset.mem_singleton_self _) T ε hTests
  have hBoth (j : Fin M.count) :
      (M.cut j).val = {0} ∨ (M.cut j).valᶜ = {0} := bipartite_cut_is_singleton (M.cut j)
  simp only [hBoth,if_true] at hM
  have hTot :
      (∑ j, M.weight j * (∑ a, (M.box j).prob (joinAt 0 u xRef) (joinAt 0 b a))) =
      p b := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [← M.decomposes]
    let menu (j : Fin 2) (x : {t : Basis (d j) // t ∈ S j}) := x.val
    have hLocal : menu 0 u = computationalBasis (d 0) := hu
    have hPos' : 0 < contractionWeight ψ 0 (fun j => star ((menu 0 u).coef j b)) := by simpa only [hLocal] using hPos
    have hSlice := joined_born_marginal ψ 0 e menu u b xRef hPos'
    rw [hLocal,hMass] at hSlice
    exact hSlice
  rw [hTot] at hM
  dsimp [ε] at hM
  linarith

theorem bipartite_original_projective_witness {d : Fin 2 → ℕ}
    (ψ : PureState d) (hψ : Genuine ψ) : HasFiniteNS2Witness ψ := by
  let V := onlyLocalBasis (0 : Fin 2) (gramPhysicalBasis ψ 0)
  let φ := toLocalCoordinates V ψ
  let p := gramEigenvalues ψ 0
  have hg : Genuine φ := genuine_of_compression ψ φ (fun i => (V i).coef)
    (fromLocalCoordinates V ψ) hψ
  have hp : ∀ a b, onePartyGram φ 0 a b = if a = b then (p a : ℂ) else 0 :=
    gram_local_schmidt ψ 0
  obtain ⟨a,b,hab,ha,hb⟩ := two_positive_schmidt_of_genuine φ hg le_rfl 0 p hp
    (gramEigenvalues_nonneg ψ 0)
  apply witness_of_local_coordinates V ψ
  rcases le_total (p b) (p a) with H | H
  · exact bipartite_schmidt_projective_witness φ p hp a b hab hb H
  · exact bipartite_schmidt_projective_witness φ p hp b a hab.symm ha H

end SingleCopyGisin
#print axioms SingleCopyGisin.bipartite_original_projective_witness
