module

public import RayPatchTerminal
public import RankAllDComplete
public import RankBipartite
public import RankProductNS2
public import RankForwardReduction

@[expose] public section

namespace SingleCopyGisin

def RayAdvance : Prop :=
  ∀ n, 3 ≤ n → ∀ ψ : QubitState n, Genuine ψ →
    ∀ {k : ℕ} {S : Finset (Fin n)} {a b : Fin n}, k+2 < n →
      a ≠ b → b ∉ S → ¬ PairD ψ a b → RayPatch ψ k S a b →
      ∃ c d : Fin n, c ≠ d ∧ d ∉ insert b S ∧ ¬ PairD ψ c d ∧
        Nonempty (RayPatch ψ (k+1) (insert b S) c d)

theorem original_gisin_from_ray_advance (advance : RayAdvance) :
    SingleCopyGisinStatement := by
  have hqubit (n : ℕ) (hn : 3 ≤ n) (ψ : QubitState n) (hψ : Genuine ψ) :
      HasFiniteNS2Witness ψ := by
    by_cases H : ∃ a b : Fin n, a ≠ b ∧ ¬ PairD ψ a b
    · refine RayPatch.witness_of_ray_patch_oracle (by omega) (fun a b => ¬ PairD ψ a b) H ?_ ?_
      · intro k S a b hk hab hb hnd W
        exact advance n hn ψ hψ hk hab hb hnd W
      · intro k S a b _ hab _ _ W
        exact W.terminal_nonzero_det hψ hab
    · let a : Fin n := ⟨0,by omega⟩
      apply allD_original_projective_witness hn ψ hψ a
      intro j hj
      by_contra hh
      exact H ⟨a,j,hj.symm,hh⟩
  intro n hn d ψ
  refine ⟨multi_party_from_bipartite_and_qubits (fun _ ψ h => bipartite_original_projective_witness ψ h)
     hqubit n hn d ψ, genuine_of_finite_projective_witness ψ⟩

end SingleCopyGisin
#print axioms SingleCopyGisin.original_gisin_from_ray_advance
