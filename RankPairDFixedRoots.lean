module

public import RankPairDReverse

@[expose] public section

open scoped BigOperators
namespace SingleCopyGisin
open PairPencil

theorem pairD_of_actual_fixed_orthogonal_roots {n r : ℕ}
    (e : Fin (3+r) ≃ Fin n) (ψ : PureState (fun _ : Fin n => 2))
    (U : Set (Fin r → Fin 2 → ℂ)) (hU : IsOpen U) (hN : U.Nonempty)
    (A B : Fin 2 → Fin 2 → ℂ)
    (hdA : ∀ j, gram A j j ≠ 0) (hdB : ∀ j, gram B j j ≠ 0)
    (hoA : gram A 0 1 = 0) (hoB : gram B 0 1 = 0)
    (projected : ∀ x ∈ U, ∃ p q : ℂ, p ≠ q ∧ ∃ wt : Fin 2 → ℂ,
      changePencil (actualThreePencil e ψ x) (pencilRootColumns p q) =
        productColumns (fun j a => wt j * A j a) B) :
    PairD ψ (e (Fin.castAdd r 0)) (e (Fin.castAdd r 1)) := by
  let F (k a b : Fin 2) (w : Fin r → Fin 2) :=
    ψ.amp (tripleFiber e (threeWord k a b) w)
  have he (x : Fin r → Fin 2 → ℂ) :
      (fun k a b => ∑ w : Fin r → Fin 2, F k a b w * ∏ i, x i (w i)) =
        actualThreePencil e ψ x := by
    funext k a b
    unfold actualThreePencil
    apply Finset.sum_congr rfl
    intro w _
    exact mul_comm _ _
  obtain ⟨V,W,h⟩ := pair_disagreement_zero_from_fixed_frame F U hU hN A B hdA hdB hoA hoB
    (fun x hx => by rw [he]; exact projected x hx)
  exact pairD_of_fixed_frames_for_every_triple_slice e ψ V W h

#print axioms pairD_of_actual_fixed_orthogonal_roots
end SingleCopyGisin
