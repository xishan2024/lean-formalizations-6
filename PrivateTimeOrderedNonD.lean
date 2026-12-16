module
public import PrivateTimeOrderedMenu
public import PrivateTimeOrderedChain
public import AssembleRayAdvance

@[expose] public section
namespace SingleCopyGisin.TimeOrdered
open scoped BigOperators
theorem qubit_ordered_witness_of_compatible_chain {n : ℕ}
    (ψ : PureState (fun _ : Fin n => 2))
    (e : ℕ → OpenEvent (I := Fin n) (fun _ => Basis 2) (fun _ => Fin 2))
    (T : ℕ → Finset (Fin n)) (b : ℕ → Fin n) (N : ℕ)
    (hfirst : T 0 = { (e 0).active }) (hlast : T N = Finset.univ)
    (hparent : ∀ j < N, (e j).active ∈ T j)
    (hT : ∀ j < N, T (j+1) = insert (b j) (T j))
    (hpos : 0 < (e N).mass (born ψ))
    (hstage : ∀ ε > 0, ∀ j < N, Nonempty (QubitStage (born ψ) (e j) (e (j+1)) (b j) ε)) :
    HasFiniteOrderInvariantK2Witness ψ := by
  classical
  by_contra hψ
  let C := (Fintype.card (Cut (Fin n)) : ℝ) * (N : ℝ)
  let p₀ := (e N).mass (born ψ)
  let ε := p₀ / (C+1)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hε : 0 < ε := div_pos hpos (by linarith)
  let stages (j : Fin N) := (hstage ε hε j j.isLt).some
  let W : Finset (Fin n → Basis 2) :=
    insert (e N).input ((Finset.univ : Finset (Fin N)).biUnion (fun j => (stages j).settings))
  let S (j : Fin n) := W.image (fun x => x j)
  have hS j : (e N).input j ∈ S j := Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)
  obtain ⟨M⟩ := ordered_for_finite_basis_menu_of_no_witness ψ hψ S
    (fun j => ⟨_,hS j⟩)
  let R (j : Fin n) (u : Basis 2) : {v : Basis 2 // v ∈ S j} :=
    if h : u ∈ S j then ⟨u,h⟩ else ⟨(e N).input j,hS j⟩
  let q : BinTable (I := Fin n) (fun _ => Basis 2) := fun x a =>
    born ψ (fun j => (R j (x j)).val) a
  have Mq : OrderInvariantK2 q := M.pullbackMenu R
  have hEq (x : Fin n → Basis 2) (hx : x ∈ W) (a : Fin n → Fin 2) :
      q x a = born ψ x a := by
    unfold q
    congr 1
    funext j
    have jj : x j ∈ S j := Finset.mem_image_of_mem _ hx
    simp [R,jj]
  have hNew (j : ℕ) (hj : j < N) : QubitStage q (e j) (e (j+1)) (b j) ε :=
    (stages ⟨j,hj⟩).changeTable (fun x hx => hEq x (Finset.mem_insert_of_mem
      (Finset.mem_biUnion.mpr ⟨⟨j,hj⟩,Finset.mem_univ _,hx⟩)))
  have H := qubit_ordered_chain_final_bound Mq e T b N ε hε.le hfirst hlast hparent hT hNew
  have hMass : (e N).mass q = p₀ := by
    simp only [OpenEvent.mass_eq_sum,p₀]
    exact Finset.sum_congr rfl fun a _ => hEq _ (Finset.mem_insert_self _ _) _
  rw [hMass] at H
  change p₀ ≤ C * ε at H
  have hposProd : (C+1)*ε = p₀ := by rw [mul_comm]; exact div_mul_cancel₀ _ (by linarith)
  linarith


variable {n : ℕ}
theorem qubit_ordered_witness_from_schmidt_edges (ψ : QubitState n)
    (events : ℕ → QubitOpen n) (visited : ℕ → Finset (Fin n)) (added : ℕ → Fin n) (N : ℕ)
    (first : visited 0 = {(events 0).active}) (last : visited N = Finset.univ)
    (current : ∀ j < N, (events j).active ∈ visited j)
    (grow : ∀ j < N, visited (j+1) = insert (added j) (visited j))
    (positive : 0 < (events N).mass (born ψ))
    (edges : ∀ j < N, Nonempty (PhysicalChainEdge ψ (events j) (events (j+1)) (added j))) :
    HasFiniteOrderInvariantK2Witness ψ := by
  apply qubit_ordered_witness_of_compatible_chain ψ events visited added N first last current grow positive
  intro ε hε j hj
  obtain ⟨S⟩ := edges j hj
  exact S.chart.stage_from_compatible_pair S.current S.chosen S.old_match S.new_match ε hε

theorem qubit_ordered_witness_from_nonempty_schmidt_chain (ψ : QubitState n)
    (events : ℕ → QubitOpen n) (visited : ℕ → Finset (Fin n)) (added : ℕ → Fin n) (N : ℕ)
    (hN : 0 < N) (first : visited 0 = {(events 0).active}) (last : visited N = Finset.univ)
    (current : ∀ j < N, (events j).active ∈ visited j)
    (grow : ∀ j < N, visited (j+1) = insert (added j) (visited j))
    (edges : ∀ j < N, Nonempty (PhysicalChainEdge ψ (events j) (events (j+1)) (added j))) :
    HasFiniteOrderInvariantK2Witness ψ := by
  apply qubit_ordered_witness_from_schmidt_edges ψ events visited added N first last current grow _ edges
  obtain ⟨S⟩ := edges (N-1) (by omega)
  have H := S.new_event_positive
  rwa [show N-1+1=N by omega] at H


variable {ψ : QubitState n}
theorem _root_.SingleCopyGisin.ChainPrefix.ordered_witness_of_full_prefix {k : ℕ} (P : ChainPrefix ψ k) (hk : 0 < k) (hfull : k+1 = n) :
    HasFiniteOrderInvariantK2Witness ψ := by
  have H := P.count k le_rfl
  have HF : P.visited k = Finset.univ := Finset.eq_univ_of_card (P.visited k) (H.trans (hfull.trans (Fintype.card_fin n).symm))
  exact qubit_ordered_witness_from_nonempty_schmidt_chain ψ P.event P.visited P.added k
    hk P.starts HF (fun j hj => P.active_mem j hj.le) P.grows P.edges

theorem _root_.SingleCopyGisin.RayPatch.ordered_witness_of_ray_patch_oracle (hn : 2 ≤ n)
    (Allowed : Fin n → Fin n → Prop)
    (initial : ∃ a b : Fin n, a ≠ b ∧ Allowed a b)
    (advance : ∀ {k S a b}, k+2 < n → a ≠ b → b ∉ S → Allowed a b →
      RayPatch ψ k S a b →
      ∃ c d : Fin n, c ≠ d ∧ d ∉ insert b S ∧ Allowed c d ∧
        Nonempty (RayPatch ψ (k+1) (insert b S) c d))
    (close : ∀ {k S a b}, k+2 = n → ∀ hab : a ≠ b, b ∉ S → Allowed a b →
      ∀ W : RayPatch ψ k S a b, ∃ z ∈ W.region, ∃ x : OutsideSettings a b,
        RealizesOutside x z ∧ Matrix.det (fun i j => (taggedFrame a b hab x).pairAmplitude ψ
          (computationalBasis 2) (computationalBasis 2) i j) ≠ 0) :
    HasFiniteOrderInvariantK2Witness ψ := by
  have H (k : ℕ) (hk : k+2 ≤ n) : ∃ S a b, a ≠ b ∧ b ∉ S ∧ Allowed a b ∧
      Nonempty (RayPatch ψ k S a b) := by
    induction k with
    | zero =>
      obtain ⟨a,b,hab,hA⟩ := initial
      exact ⟨{a},a,b,hab,by simpa using hab.symm,hA,⟨RayPatch.startPatch ψ a b hab⟩⟩
    | succ k ih =>
      obtain ⟨S,a,b,hab,hb,hA,⟨W⟩⟩ := ih (by omega)
      obtain ⟨c,d,hcd,hd,hA',W'⟩ := advance (by omega) hab hb hA W
      exact ⟨insert b S,c,d,hcd,hd,hA',W'⟩
  let k := n-2
  have hk : k+2=n := by dsimp [k]; omega
  obtain ⟨S,a,b,hab,hb,hA,⟨W⟩⟩ := H k hk.le
  obtain ⟨z,hz,x,hx,hdet⟩ := close hk hab hb hA W
  obtain ⟨P,_⟩ := W.close_from_nonzero_det hab hb z hz x hx hdet
  exact P.ordered_witness_of_full_prefix (by omega) hk


theorem qubit_nonD_ordered_witness (n : ℕ) (hn : 3 ≤ n) (ψ : QubitState n) (hψ : Genuine ψ)
    (H : ∃ a b : Fin n, a ≠ b ∧ ¬ PairD ψ a b) : HasFiniteOrderInvariantK2Witness ψ := by
  refine RayPatch.ordered_witness_of_ray_patch_oracle (by omega) (fun a b => ¬ PairD ψ a b) H ?_ ?_
  · intro k S a b hk hab hb hnd W
    exact rayAdvance n hn ψ hψ hk hab hb hnd W
  · intro k S a b _ hab _ _ W
    exact W.terminal_nonzero_det hψ hab

#print axioms qubit_nonD_ordered_witness
end SingleCopyGisin.TimeOrdered
