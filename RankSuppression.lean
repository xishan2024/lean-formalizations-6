module

public import RankActualPair
public import RankRefinement

@[expose] public section

namespace SingleCopyGisin
open HighRank
open scoped BigOperators

noncomputable def computationalBasis (k : ℕ) : Basis k where
  coef z a := unitCoord a z
  inner a b := by
    classical
    rw [Finset.sum_eq_single a]
    · simp [unitCoord]
    · intro j _ hj
      simp [unitCoord,hj]
    · simp

variable {L : Type} [Fintype L] {n : ℕ} {d : Fin n → ℕ}

/-- Under the pairwise zero-overlap implication of Eq. (13), the actual
three projective settings remove precisely the singleton contributions up to
the total finite chain-error budget. -/
theorem singleton_suppression_from_contraction_overlap
    (ψ : PureState d) (i : Fin n)
    (w : L → ℝ) (hw : ∀ k, 0 ≤ w k)
    (assign : L → Basis (d i) → Fin (d i))
    (zero_overlap_excludes : ∀ U V : Basis (d i), ∀ a b,
      contractionInner ψ i (fun j => U.coef j a) (fun j => V.coef j b) = 0 →
      wm w (fun k => assign k U = a ∧ assign k V = b) ≤ 0)
    (U V W : Basis (d i)) (i₀ a b c : Fin (d i))
    (hWV : contractionInner ψ i (fun j => W.coef j c) (fun j => V.coef j b) = 0)
    (hV : ∀ q ≠ b, contractionInner ψ i (unitCoord i₀) (fun j => V.coef j q) = 0 ∨
      contractionInner ψ i (fun j => U.coef j a) (fun j => V.coef j q) = 0)
    (hW : ∀ q ≠ c, contractionInner ψ i (unitCoord i₀) (fun j => W.coef j q) = 0 ∨
      contractionInner ψ i (fun j => U.coef j a) (fun j => W.coef j q) = 0)
    (ε : Fin (d i) → ℝ)
    (chain_cost : ∀ q ≠ i₀, wm w (fun k => assign k (computationalBasis (d i)) = q) ≤ ε q) :
    wm w (fun k => assign k U = a) ≤ ∑ q ∈ Finset.univ.erase i₀, ε q := by
  refine singleton_weight_le_sum_chain_cost w hw assign (computationalBasis _) U V W i₀ a b c
    ε ?_ ?_ ?_ chain_cost
  · intro q hq
    rcases hV q hq with H | H
    · exact (wm_mono w hw (fun _ h => ⟨h.1,h.2.2⟩)).trans
        (zero_overlap_excludes (computationalBasis _) V i₀ q H)
    · exact (wm_mono w hw (fun _ h => h.2)).trans (zero_overlap_excludes U V a q H)
  · intro q hq
    rcases hW q hq with H | H
    · exact (wm_mono w hw (fun _ h => ⟨h.1,h.2.2⟩)).trans
        (zero_overlap_excludes (computationalBasis _) W i₀ q H)
    · exact (wm_mono w hw (fun _ h => h.2)).trans (zero_overlap_excludes U W a q H)
  · exact (wm_mono w hw (fun _ h => h.symm)).trans (zero_overlap_excludes W V c b hWV)

end SingleCopyGisin
#print axioms SingleCopyGisin.singleton_suppression_from_contraction_overlap
