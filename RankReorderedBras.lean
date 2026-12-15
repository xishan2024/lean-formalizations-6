module

public import RankTailBras
public import Mathlib.Topology.MetricSpace.Pseudo.Pi

@[expose] public section

open scoped BigOperators
namespace SingleCopyGisin

noncomputable def reorderQubits {m n : ℕ} (e : Fin m ≃ Fin n)
    (ψ : PureState (fun _ : Fin n => 2)) : PureState (fun _ : Fin m => 2) where
  amp z := ψ.amp (fun j => z (e.symm j))
  norm_one := by
    let W : (Fin m → Fin 2) ≃ (Fin n → Fin 2) :=
      Equiv.piCongrLeft (fun _ => Fin 2) e
    calc
      (∑ z : Fin m → Fin 2, ‖ψ.amp (fun j => z (e.symm j))‖^2) =
          ∑ z : Fin m → Fin 2, ‖ψ.amp (W z)‖^2 := by
        apply Finset.sum_congr rfl
        intro z _
        congr 3
        funext j
        simp [W, Equiv.piCongrLeft_apply]
      _ = ∑ z : Fin n → Fin 2, ‖ψ.amp z‖^2 := W.sum_comp (fun z : Fin n → Fin 2 => ‖ψ.amp z‖^2)
      _ = 1 := ψ.norm_one

theorem reorderQubits_genuine {m n : ℕ} (e : Fin m ≃ Fin n)
    (ψ : PureState (fun _ : Fin n => 2)) (hψ : Genuine ψ) :
    Genuine (reorderQubits e ψ) := by
  classical
  intro S hS hSu hProduct
  obtain ⟨f,g,hfg⟩ := hProduct
  let T := S.map e.toEmbedding
  have hTm (j : Fin m) : e j ∈ T ↔ j ∈ S := Finset.mem_map' e.toEmbedding
  have hTp : Proper T := by
    refine ⟨hS.map,fun h => hSu (Finset.eq_univ_of_forall fun j => (hTm j).mp (h ▸ Finset.mem_univ _))⟩
  apply hψ T hTp.1 hTp.2
  let f' (a : T → Fin 2) : ℂ :=
    f (fun j => a ⟨e j.val,(hTm j.val).mpr j.property⟩)
  let g' (b : (Tᶜ : Finset (Fin n)) → Fin 2) : ℂ :=
    g (fun j => b ⟨e j.val, Finset.mem_compl.mpr fun hm => Finset.mem_compl.mp j.property ((hTm j.val).mp hm)⟩)
  refine ⟨f',g',fun z => ?_⟩
  have hh := hfg (fun j => z (e j))
  have eq : (fun j => z (e (e.symm j))) = z := by
    funext j
    rw [Equiv.apply_symm_apply]
  change ψ.amp (fun j => z (e (e.symm j))) = _ at hh
  rw [eq] at hh
  exact hh

theorem choose_reordered_tail_bras_in_open_patch {m r n : ℕ} (hm : 2 ≤ m)
    (e : Fin (m+r) ≃ Fin n) (ψ : PureState (fun _ : Fin n => 2)) (hψ : Genuine ψ)
    (U : Set (Fin r → Fin 2 → ℂ)) (hU : IsOpen U) (hN : U.Nonempty) :
    ∃ v ∈ U, ∃ φ : PureState (fun _ : Fin m => 2), Genuine φ ∧
      ∃ c : ℂ, c ≠ 0 ∧ ∀ z : Fin m → Fin 2,
        (∑ w : Fin r → Fin 2,
          (∏ i, v i (w i)) * ψ.amp (fun j => Fin.append z w (e.symm j))) =
          c * φ.amp z := by
  obtain ⟨v₀,hv₀⟩ := hN
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hU v₀ hv₀
  obtain ⟨v,hv,φ,hφ,c,hc,hs⟩ := choose_tail_bras_in_product_patch hm
    (reorderQubits e ψ) (reorderQubits_genuine e ψ hψ)
    (fun i => Metric.ball (v₀ i) ε) (fun _ => Metric.isOpen_ball)
    (fun i => ⟨v₀ i,Metric.mem_ball_self hε⟩)
  refine ⟨v,hball ?_,φ,hφ,c,hc,hs⟩
  rw [ball_pi _ hε]
  simp [Set.mem_pi,hv]

#print axioms choose_reordered_tail_bras_in_open_patch
end SingleCopyGisin
