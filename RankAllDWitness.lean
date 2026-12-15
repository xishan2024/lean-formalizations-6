module

public import RankAllDAlign

@[expose] public section

open scoped BigOperators
namespace SingleCopyGisin

theorem single_word_product_across {n : ℕ} (φ : PureState (fun _ : Fin n => 2))
    (S : Finset (Fin n)) (k : Fin 2) (c : ℂ)
    (h : ∀ z : Fin n → Fin 2, φ.amp z = if z = (fun _ => k) then c else 0) :
    ProductAcross φ S := by
  classical
  refine ⟨fun u => if (∀ i : S, u i = k) then c else 0,
    fun v => if (∀ i : (Sᶜ : Finset (Fin n)), v i = k) then 1 else 0, ?_⟩
  intro z
  change φ.amp z =
    (if (∀ i : S, z i = k) then c else 0) *
      (if (∀ i : (Sᶜ : Finset (Fin n)), z i = k) then 1 else 0)
  rw [h z]
  by_cases hL : ∀ i : S, z i = k <;>
    by_cases hR : ∀ i : (Sᶜ : Finset (Fin n)), z i = k
  · have hc : z = fun _ => k := by
      funext i
      by_cases hi : i ∈ S
      · exact hL ⟨i,hi⟩
      · exact hR ⟨i, Finset.mem_compl.mpr hi⟩
    simp only [if_pos hc, if_pos hL, if_pos hR, mul_one]
  · have hn : z ≠ fun _ => k := by intro he; exact hR (by simp [he])
    simp only [if_neg hn, if_pos hL, if_neg hR, mul_zero]
  · have hn : z ≠ fun _ => k := by intro he; exact hL (by simp [he])
    simp only [if_neg hn, if_neg hL, if_pos hR, zero_mul]
  · have hn : z ≠ fun _ => k := by intro he; exact hL (by simp [he])
    simp only [if_neg hn, if_neg hL, if_neg hR, zero_mul]

theorem allD_original_projective_witness_of_ghz {n : ℕ} (hn : 3 ≤ n)
    (ψ : PureState (fun _ : Fin n => 2)) (hψ : Genuine ψ) (a : Fin n)
    (hd : ∀ j, j ≠ a → PairD ψ a j)
    (ghz : ∀ (φ : PureState (fun _ : Fin n => 2)) (α β : ℂ), α ≠ 0 → β ≠ 0 →
      (∀ z, φ.amp z =
        (if z = (fun _ => 0) then α else 0) + (if z = (fun _ => 1) then β else 0)) →
      HasFiniteNS2Witness φ) : HasFiniteNS2Witness ψ := by
  classical
  obtain ⟨V,hV⟩ := allD_aligned_ghz (by omega) ψ hψ a hd
  let φ := toLocalCoordinates V ψ
  have hg : Genuine φ :=
    genuine_of_compression ψ φ _ (fromLocalCoordinates V ψ) hψ
  let α := φ.amp (fun _ => 0)
  let β := φ.amp (fun _ => 1)
  let S : Finset (Fin n) := {a}
  have hS : S ≠ Finset.univ := by
    intro hh
    have hc := congrArg Finset.card hh
    simp [S] at hc
    omega
  have hα : α ≠ 0 := by
    intro e
    apply hg S (by simp [S]) hS
    apply single_word_product_across φ S 1 β
    intro z
    change φ.amp z = _
    simpa only [show (toLocalCoordinates V ψ).amp (fun _ => 0) = 0 from e, ite_self, zero_add] using hV z
  have hβ : β ≠ 0 := by
    intro e
    apply hg S (by simp [S]) hS
    apply single_word_product_across φ S 0 α
    intro z
    change φ.amp z = _
    simpa only [show (toLocalCoordinates V ψ).amp (fun _ => 1) = 0 from e, ite_self, add_zero] using hV z
  apply witness_of_local_coordinates V ψ
  exact ghz φ α β hα hβ hV

#print axioms allD_original_projective_witness_of_ghz
end SingleCopyGisin

