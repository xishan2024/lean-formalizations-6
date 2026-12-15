module

public import RankReorderedBras
public import RankThreePencil

@[expose] public section

namespace SingleCopyGisin
open scoped BigOperators

noncomputable def actualThreePencil {n r : ℕ} (e : Fin (3+r) ≃ Fin n)
    (ψ : PureState (fun _ : Fin n => 2)) (x : Fin r → Fin 2 → ℂ)
    (k a b : Fin 2) : ℂ :=
  ∑ w : Fin r → Fin 2, (∏ i, x i (w i)) *
    ψ.amp (fun j => Fin.append (threeWord k a b) w (e.symm j))

theorem scaled_pencil_contract (K : Fin 2 → Fin 2 → Fin 2 → ℂ)
    (t : ℂ) (x : Fin 2 → ℂ) (a b : Fin 2) :
    contractSlices (fun k i j => t * K k i j) x a b = t * contractSlices K x a b := by
  simp only [contractSlices,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem scaled_pencil_minor (K : Fin 2 → Fin 2 → Fin 2 → ℂ)
    (t : ℂ) (x : Fin 2 → ℂ) :
    qubitMinor (contractSlices (fun k i j => t * K k i j) x) =
      t^2 * qubitMinor (contractSlices K x) := by
  simp only [qubitMinor,scaled_pencil_contract]
  ring

theorem choose_actual_threePencil_in_open_patch {n r : ℕ} (e : Fin (3+r) ≃ Fin n)
    (ψ : PureState (fun _ : Fin n => 2)) (hψ : Genuine ψ)
    (U : Set (Fin r → Fin 2 → ℂ)) (hU : IsOpen U) (hN : U.Nonempty) :
    ∃ x ∈ U, Function.Injective (contractSlices (actualThreePencil e ψ x)) ∧
      ∃ y, qubitMinor (contractSlices (actualThreePencil e ψ x) y) ≠ 0 := by
  obtain ⟨x,hx,φ,hφ,t,ht,he⟩ := choose_reordered_tail_bras_in_open_patch (m := 3) (by decide)
    e ψ hψ U hU hN
  have H : actualThreePencil e ψ x = fun k a b => t * threePencil φ k a b := by
    funext k a b
    exact he (threeWord k a b)
  refine ⟨x,hx,?_,?_⟩
  · rw [H]
    intro p q hpq
    apply genuine_threePencil_injective φ hφ
    funext a b
    have hh := congrFun (congrFun hpq a) b
    simp only [scaled_pencil_contract] at hh
    exact mul_left_cancel₀ ht hh
  · obtain ⟨y,hy⟩ := genuine_threePencil_det_nonzero φ hφ
    refine ⟨y,?_⟩
    rw [H,scaled_pencil_minor]
    exact mul_ne_zero (pow_ne_zero _ ht) hy

#print axioms choose_actual_threePencil_in_open_patch
end SingleCopyGisin
