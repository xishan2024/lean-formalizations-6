module

public import RankAllDWitness
public import GHZWitness

@[expose] public section

namespace SingleCopyGisin
theorem allD_original_projective_witness {n : ℕ} (hn : 3 ≤ n)
    (ψ : PureState (fun _ : Fin n => 2)) (hψ : Genuine ψ) (a : Fin n)
    (hd : ∀ j, j ≠ a → PairD ψ a j) : HasFiniteNS2Witness ψ := by
  apply allD_original_projective_witness_of_ghz hn ψ hψ a hd
  intro φ α β hα hβ h
  apply ghz_aligned_has_finite_witness hn φ α β hα hβ
  intro z
  simpa only [GHZ.amp] using h z
end SingleCopyGisin
#print axioms SingleCopyGisin.allD_original_projective_witness
