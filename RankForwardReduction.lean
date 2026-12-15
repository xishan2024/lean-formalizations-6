module

public import RankHighComplete
public import RankQubitCompress
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

namespace SingleCopyGisin

/-- The arbitrary local dimension theorem reduces to the two-party base and
the all-multiqubit theorem. Every reduction preserves the original-copy
measurement interpretation. -/
theorem multi_party_from_bipartite_and_qubits
    (base : ∀ (d : Fin 2 → ℕ) (ψ : PureState d),
      Genuine ψ → HasFiniteNS2Witness ψ)
    (qubits : ∀ n, 3 ≤ n →
      ∀ ψ : PureState (fun _ : Fin n => 2), Genuine ψ → HasFiniteNS2Witness ψ) :
    ∀ n, 2 ≤ n → ∀ (d : Fin n → ℕ) (ψ : PureState d), Genuine ψ → HasFiniteNS2Witness ψ := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn d ψ hψ
    by_cases h₂ : n = 2
    · subst n
      exact base d ψ hψ
    · have h₃ : 3 ≤ n := by omega
      by_cases h : ∀ j, (gramMatrix ψ j).rank ≤ 2
      · exact all_local_rank_le_two_of_qubit_witness ψ hψ hn h (qubits n h₃)
      · push_neg at h
        obtain ⟨i,hi⟩ := h
        cases n with
        | zero => omega
        | succ k =>
          exact high_rank_original_induction_step ψ hψ i (finSuccAboveEquiv i)
            (by omega) (by omega) (ih k (by omega) (by omega))

end SingleCopyGisin
#print axioms SingleCopyGisin.multi_party_from_bipartite_and_qubits
