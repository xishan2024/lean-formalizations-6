module

public import StageAssembly

@[expose] public section

namespace SingleCopyGisin
open scoped BigOperators
variable {I : Type} [Fintype I] [DecidableEq I]
variable {X : I → Type}
local notation "A" => (fun _ : I => Fin 2)

noncomputable def SchmidtReachable.settings {p : BinTable X} {e f : OpenEvent X A}
    (h : SchmidtReachable p e f) : Finset (Config X) := by
  classical
  cases h with
  | same _ => exact ∅
  | swap x _ _ _ _ _ _ _ => exact {x}

noncomputable def SchmidtReachable.changeTable {p q : BinTable X} {e f : OpenEvent X A}
    (h : SchmidtReachable p e f) (heq : ∀ x ∈ h.settings, ∀ a, q x a = p x a) :
    SchmidtReachable q e f := by
  cases h with
  | same h => exact .same h
  | swap x y a b ha hb h₁ h₂ =>
    exact .swap x y a b ha hb
      (fun u hu => (heq x (by simp [SchmidtReachable.settings]) _).trans (h₁ u hu))
      (fun v hv => (heq x (by simp [SchmidtReachable.settings]) _).trans (h₂ v hv))

noncomputable def PairFrame.Path.settings {F : PairFrame X} (V : F.Path) : Finset (Config X) := by
  classical
  exact (Finset.range V.length).biUnion fun j =>
    {F.inputAt (V.aSetting j) (V.bSetting j), F.inputAt (V.aSetting j) (V.bSetting (j+1))}

theorem PairFrame.Path.firstMismatch_changeTable {F : PairFrame X} (V : F.Path)
    {p q : BinTable X} (h : ∀ x ∈ V.settings, ∀ a, q x a = p x a) {j : ℕ} (hj : j < V.length) :
    V.firstMismatch q j = V.firstMismatch p j := by
  apply h
  classical
  exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj, Finset.mem_insert_self _ _⟩

theorem PairFrame.Path.nextMismatch_changeTable {F : PairFrame X} (V : F.Path)
    {p q : BinTable X} (h : ∀ x ∈ V.settings, ∀ a, q x a = p x a) {j : ℕ} (hj : j < V.length) :
    V.nextMismatch q j = V.nextMismatch p j := by
  apply h
  classical
  exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj,
    Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩

noncomputable def QubitStage.settings {p : BinTable X} {e f : OpenEvent X A}
    {b : I} {ε : ℝ} (h : QubitStage p e f b ε) : Finset (Config X) := by
  classical
  exact h.closePath.settings ∪ h.comparePath.settings ∪ h.finishNew.settings

noncomputable def QubitStage.changeTable {p q : BinTable X} {e f : OpenEvent X A}
    {b : I} {ε : ℝ} (h : QubitStage p e f b ε) (hc : ∀ x ∈ h.settings, ∀ a, q x a = p x a) :
    QubitStage q e f b ε := by
  classical
  have Hc : ∀ x ∈ h.closePath.settings, ∀ a, q x a = p x a := fun x hx =>
    hc x (Finset.mem_union_left _ (Finset.mem_union_left _ hx))
  have Hp : ∀ x ∈ h.comparePath.settings, ∀ a, q x a = p x a := fun x hx =>
    hc x (Finset.mem_union_left _ (Finset.mem_union_right _ hx))
  have Hr : ∀ x ∈ h.finishNew.settings, ∀ a, q x a = p x a := fun x hx =>
    hc x (Finset.mem_union_right _ hx)
  refine {
    frame := h.frame
    first_eq := h.first_eq
    second_eq := h.second_eq
    closePath := h.closePath
    comparePath := h.comparePath
    sameStart := h.sameStart
    finishOld := h.finishOld
    finishNew := h.finishNew.changeTable Hr
    closedLength := h.closedLength
    closedSetting := h.closedSetting
    closedOutcome := h.closedOutcome
    closedZero := fun j hj => (h.closePath.firstMismatch_changeTable Hc hj).trans (h.closedZero j hj)
    compareZero := fun j hj => (h.comparePath.firstMismatch_changeTable Hp hj).trans (h.compareZero j hj)
    closedCost := ?_
    compareCost := ?_ }
  · exact (Finset.sum_congr rfl fun _ hj => h.closePath.nextMismatch_changeTable Hc
        (Finset.mem_range.mp hj)).le.trans h.closedCost
  · exact (Finset.sum_congr rfl fun _ hj => h.comparePath.nextMismatch_changeTable Hp
        (Finset.mem_range.mp hj)).le.trans h.compareCost

/-- Finite extraction: a compatible chain need only be specified on actual
    ordered bases; auxiliary settings that depend on ε are gathered into
    one finite menu. Endpoints remain independent of ε. -/
theorem qubit_witness_of_compatible_chain {n : ℕ}
    (ψ : PureState (fun _ : Fin n => 2))
    (e : ℕ → OpenEvent (I := Fin n) (fun _ => Basis 2) (fun _ => Fin 2))
    (T : ℕ → Finset (Fin n)) (b : ℕ → Fin n) (N : ℕ)
    (hfirst : T 0 = { (e 0).active }) (hlast : T N = Finset.univ)
    (hparent : ∀ j < N, (e j).active ∈ T j)
    (hT : ∀ j < N, T (j+1) = insert (b j) (T j))
    (hpos : 0 < (e N).mass (born ψ))
    (hstage : ∀ ε > 0, ∀ j < N, Nonempty (QubitStage (born ψ) (e j) (e (j+1)) (b j) ε)) :
    HasFiniteNS2Witness ψ := by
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
  obtain ⟨M⟩ := ns2_for_finite_basis_menu_of_no_witness ψ hψ S
    (fun j => ⟨_,hS j⟩)
  let R (j : Fin n) (u : Basis 2) : {v : Basis 2 // v ∈ S j} :=
    if h : u ∈ S j then ⟨u,h⟩ else ⟨(e N).input j,hS j⟩
  let q : BinTable (I := Fin n) (fun _ => Basis 2) := fun x a =>
    born ψ (fun j => (R j (x j)).val) a
  have Mq : NS2 q := M.pullbackMenu R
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
  have H := qubit_chain_final_bound Mq e T b N ε hε.le hfirst hlast hparent hT hNew
  have hMass : (e N).mass q = p₀ := by
    simp only [OpenEvent.mass_eq_sum,p₀]
    exact Finset.sum_congr rfl fun a _ => hEq _ (Finset.mem_insert_self _ _) _
  rw [hMass] at H
  change p₀ ≤ C * ε at H
  have hposProd : (C+1)*ε = p₀ := by rw [mul_comm]; exact div_mul_cancel₀ _ (by linarith)
  linarith

end SingleCopyGisin

#print axioms SingleCopyGisin.qubit_witness_of_compatible_chain
