module

public import RankEq7Menu

@[expose] public section

namespace SingleCopyGisin
open HighRank
open scoped BigOperators

variable {n : ℕ} {d : Fin n → ℕ}

theorem finite_tests_suppress_selected_singleton (ψ : PureState d) (i : Fin n)
    (p : Fin (d i) → ℝ)
    (hSchmidt : ∀ k l, onePartyGram ψ i k l = if k = l then (p k : ℂ) else 0)
    (p₀ : ∀ x, 0 ≤ p x) (i₀ : Fin (d i)) (hi₀ : ∀ x, p x ≤ p i₀)
    (U V W : Basis (d i)) (a b c : Fin (d i))
    (hWV : contractionInner ψ i (fun j => W.coef j c) (fun j => V.coef j b) = 0)
    (hV : ∀ q ≠ b, contractionInner ψ i (unitCoord i₀) (fun j => V.coef j q) = 0 ∨
      contractionInner ψ i (fun j => U.coef j a) (fun j => V.coef j q) = 0)
    (hW : ∀ q ≠ c, contractionInner ψ i (unitCoord i₀) (fun j => W.coef j q) = 0 ∨
      contractionInner ψ i (fun j => U.coef j a) (fun j => W.coef j q) = 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ T : Finset (OverlapTest (d i)),
      ∀ {L : Type} [Fintype L] (w : L → ℝ) (hw : ∀ l, 0 ≤ w l)
        (A : L → Basis (d i) → Fin (d i)),
        (∀ t ∈ T, wm w (fun l => A l t.1.1 = t.1.2 ∧ A l t.2.1 = t.2.2) ≤ overlapRatio p t.1 t.2) →
        wm w (fun l => A l U = a) ≤ ε := by
  classical
  obtain ⟨T,hT⟩ := eq7_finite_tests_all_nonleading p i₀ ε hε hi₀ p₀
  let P : Finset (Basis (d i)) := {computationalBasis (d i),U,V,W}
  let Q : Finset (ProjectiveOutcome (d i)) := P.product Finset.univ
  refine ⟨T ∪ Q.product Q,fun w hw A hS => ?_⟩
  have hAll (M N : Basis (d i)) (hm : M ∈ P) (hn : N ∈ P) (x y : Fin (d i)) :
      wm w (fun l => A l M = x ∧ A l N = y) ≤ overlapRatio p (M,x) (N,y) := by
    have hx : ((M,x) : ProjectiveOutcome (d i)) ∈ Q :=
      Finset.mem_product.mpr ⟨hm,Finset.mem_univ _⟩
    have hy : ((N,y) : ProjectiveOutcome (d i)) ∈ Q :=
      Finset.mem_product.mpr ⟨hn,Finset.mem_univ _⟩
    exact hS ((M,x),(N,y)) (Finset.mem_union_right _ (Finset.mem_product.mpr ⟨hx,hy⟩))
  have hZero (M N : Basis (d i)) (hm : M ∈ P) (hn : N ∈ P) (x y : Fin (d i))
      (h : contractionInner ψ i (fun j => M.coef j x) (fun j => N.coef j y) = 0) :
      wm w (fun l => A l M = x ∧ A l N = y) ≤ 0 := by
    have hs := hAll M N hm hn x y
    rw [contractionInner_schmidt ψ i p hSchmidt] at h
    have hz : overlapRatio p (M,x) (N,y) = 0 := by
      change ‖ambientDiagInner p (fun j => N.coef j y) (fun j => M.coef j x)‖^2 / _ = _
      simp [h]
    exact hs.trans (le_of_eq hz)
  have hMiss := hT w hw A (fun t ht => hS t (Finset.mem_union_left _ ht)) (fun j hj => by
    have ht := hAll (computationalBasis _) (computationalBasis _) (by simp [P]) (by simp [P]) j j
    have hzero : overlapRatio p (computationalBasis _,j) (computationalBasis _,j) = 0 := by
      change ‖ambientDiagInner p (unitCoord j) (unitCoord j)‖^2 / schmidtMass p (unitCoord j) = 0
      have hM : schmidtMass p (unitCoord j) = p j := by
        unfold schmidtMass
        rw [Finset.sum_eq_single j]
        · simp [unitCoord]
        · intro z _ hz; simp [unitCoord,hz]
        · simp
      rw [hM,hj,div_zero]
    rw [hzero] at ht
    exact (wm_mono w hw (fun _ hk => ⟨hk,hk⟩)).trans ht)
  apply le_trans ?_ hMiss
  refine singleton_weight_le_miss w hw A (computationalBasis _) U V W i₀ a b c ?_ ?_ ?_
  · intro y hy
    rcases hV y hy with h | h
    · exact (wm_mono w hw (fun _ h => ⟨h.1,h.2.2⟩)).trans
        (hZero (computationalBasis _) V (by simp [P]) (by simp [P]) i₀ y h)
    · exact (wm_mono w hw (fun _ h => h.2)).trans
        (hZero U V (by simp [P]) (by simp [P]) a y h)
  · intro y hy
    rcases hW y hy with h | h
    · exact (wm_mono w hw (fun _ h => ⟨h.1,h.2.2⟩)).trans
        (hZero (computationalBasis _) W (by simp [P]) (by simp [P]) i₀ y h)
    · exact (wm_mono w hw (fun _ h => h.2)).trans
        (hZero U W (by simp [P]) (by simp [P]) a y h)
  · exact (wm_mono w hw (fun _ h => h.symm)).trans
      (hZero W V (by simp [P]) (by simp [P]) c b hWV)

end SingleCopyGisin
#print axioms SingleCopyGisin.finite_tests_suppress_selected_singleton
