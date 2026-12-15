module

public import RankSuppressionTests

@[expose] public section

namespace SingleCopyGisin
open HighRank
open scoped BigOperators

variable {n : ℕ} {d : Fin n → ℕ}

theorem max_schmidt_and_two_positive {k : ℕ} (p : Fin k → ℝ)
    (h : ∃ a b c : Fin k, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ 0 < p a ∧ 0 < p b ∧ 0 < p c) :
    ∃ a b c : Fin k, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ 0 < p a ∧ 0 < p b ∧ 0 < p c ∧
      ∀ j, p j ≤ p a := by
  obtain ⟨r,s,t,hrs,hrt,hst,hpr,hps,hpt⟩ := h
  obtain ⟨a,_,ha⟩ := Finset.exists_max_image Finset.univ p ⟨r,Finset.mem_univ _⟩
  have hMax (j : Fin k) : p j ≤ p a := ha j (Finset.mem_univ _)
  have hPa : 0 < p a := hpr.trans_le (hMax r)
  by_cases har : a = r
  · exact ⟨a,s,t,har ▸ hrs,har ▸ hrt,hst,hPa,hps,hpt,hMax⟩
  · by_cases has : a = s
    · exact ⟨a,r,t,har,has ▸ hst,hrt,hPa,hpr,hpt,hMax⟩
    · exact ⟨a,r,s,har,has,hrs,hPa,hpr,hps,hMax⟩

/-- A fixed GME contraction and, for every tolerance, one finite suite of
physical Eq. (13) tests implying suppression. This is the analytic input
needed by the actual original finite NS2 model extraction. The family of
tests varies with tolerance; the original selected ray and its lower-party
state do not. -/
theorem high_rank_physical_suppression_interface (ψ : PureState d) (hψ : Genuine ψ)
    (i : Fin n) (p : Fin (d i) → ℝ)
    (hp : ∀ k l, onePartyGram ψ i k l = if k = l then (p k : ℂ) else 0)
    (h₀ : ∀ j, 0 ≤ p j)
    (h3 : ∃ a b c : Fin (d i), a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ 0 < p a ∧ 0 < p b ∧ 0 < p c) :
    ∃ (U : Basis (d i)) (a : Fin (d i)),
      rankContractGenuine ψ i (fun j => star (U.coef j a)) ∧
      (∀ ε > 0, ∃ T : Finset (OverlapTest (d i)),
        ∀ {L : Type} [Fintype L] (w : L → ℝ) (hw : ∀ l, 0 ≤ w l)
          (A : L → Basis (d i) → Fin (d i)),
          (∀ t ∈ T, wm w (fun l => A l t.1.1 = t.1.2 ∧ A l t.2.1 = t.2.2) ≤
            ‖contractionInner ψ i t.1.ray t.2.ray‖^2 /
              contractionWeight ψ i (fun j => star (t.1.ray j))) →
          wm w (fun l => A l U = a) ≤ ε) := by
  classical
  obtain ⟨i₀,i₁,i₂,h01,h02,h12,hp₀,hp₁,hp₂,hmax⟩ := max_schmidt_and_two_positive p h3
  obtain ⟨U,V,W,a,b,c,hG,hWV,hV,hW⟩ :=
    actual_high_rank_projection_settings ψ hψ i p hp i₀ i₁ i₂ h01 h02 h12 hp₀ hp₁ hp₂
  refine ⟨U,a,hG,fun ε hε => ?_⟩
  obtain ⟨T,hT⟩ := finite_tests_suppress_selected_singleton ψ i p hp h₀ i₀ hmax U V W a b c hWV hV hW ε hε
  refine ⟨T,fun w hw A hAB => hT w hw A fun t ht => ?_⟩
  simpa only [contractionInner_schmidt ψ i p hp,schmidtMass_actual ψ i p hp,overlapRatio] using hAB t ht

end SingleCopyGisin
#print axioms SingleCopyGisin.high_rank_physical_suppression_interface
