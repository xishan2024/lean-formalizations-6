module

public import RankEq13Assembly
public import RankSpectral

@[expose] public section

namespace SingleCopyGisin
open scoped BigOperators
variable {n m : ℕ} {d : Fin n → ℕ}

theorem high_rank_schmidt_induction_step (ψ : PureState d) (hψ : Genuine ψ)
    (i : Fin n) (e : Fin m ≃ Apart i) (hm : 2 ≤ m)
    (p : Fin (d i) → ℝ)
    (hp : ∀ k l, onePartyGram ψ i k l = if k = l then (p k : ℂ) else 0)
    (h₀ : ∀ j, 0 ≤ p j)
    (h3 : ∃ a b c : Fin (d i), a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ 0 < p a ∧ 0 < p b ∧ 0 < p c)
    (ih : ∀ (D : Fin m → ℕ) (φ : PureState D), Genuine φ → HasFiniteNS2Witness φ) :
    HasFiniteNS2Witness ψ := by
  classical
  by_contra hn
  obtain ⟨U,a,hG,tests⟩ := high_rank_physical_suppression_interface ψ hψ i p hp h₀ h3
  let tx := fun j => star (U.coef j a)
  have hnz := rankContract_nonzero_of_genuine ψ i e hm hG
  have hpos := contractionWeight_pos ψ i tx hnz
  obtain ⟨k,hk,W,hW⟩ := ih _ (normalizedContraction ψ i e tx hpos)
    (normalizedContraction_genuine ψ i e tx hpos hG)
  obtain ⟨aRef,haRef⟩ : ∃ z : RWord d i, rankContract ψ i tx z ≠ 0 := by
    by_contra! hh
    exact hnz (funext hh)
  let j₀ : Fin m := ⟨0,by omega⟩
  let j₁ : Fin m := ⟨1,by omega⟩
  have jdiff : j₀ ≠ j₁ := by
    intro h
    exact (by decide : (0:ℕ) ≠ 1) (congrArg Fin.val h)
  let cRef : Cut (Apart i) := ⟨{e j₀},Finset.singleton_nonempty _,fun hh =>
    jdiff (e.injective ((Finset.mem_singleton.mp (hh ▸ Finset.mem_univ (e j₁))).symm))⟩
  let defaults := joinAt (D := fun j => Basis (d j)) i U (fun j => computationalBasis (d j.val))
  let added (q : Σ j : Fin m, Fin (k j)) :=
    Function.update defaults (e q.1).val (W q.1 q.2)
  let pref (j : Fin n) := insert (defaults j) (Finset.univ.image (fun q => added q j))
  let defx (j : Fin n) : {v : Basis (d j) // v ∈ pref j} := ⟨defaults j,Finset.mem_insert_self _ _⟩
  have hu : U ∈ pref i := by
    have h : defaults i = U := joinAt_self (D := fun j => Basis (d j)) i U _
    rw [← h]
    exact Finset.mem_insert_self _ _
  have hmem (j : Fin m) (q : Fin (k j)) : W j q ∈ pref (e j).val := by
    apply Finset.mem_insert_of_mem
    have hh := Finset.mem_image_of_mem (fun z : Σ j : Fin m, Fin (k j) => added z (e j).val)
      (Finset.mem_univ ⟨j,q⟩)
    simpa [added] using hh
  apply high_rank_original_induct_varying_menus ψ i e U a hpos k W aRef cRef hW
  intro ε hε
  obtain ⟨T,hT⟩ := tests ε hε
  obtain ⟨S,hS,u,hu',xRef,M,hM⟩ := exists_common_menu_small_singleton ψ hn i e pref
    defx aRef U a hu T ε hT
  refine ⟨(fun j => {b : Basis (d j) // b ∈ S j}), (fun _ b => b.val),u,hu',xRef,
    (fun j t => ⟨W j t,hS _ (hmem j t)⟩),(fun _ _ => rfl),M,hM⟩

theorem high_rank_original_induction_step (ψ : PureState d) (hψ : Genuine ψ)
    (i : Fin n) (e : Fin m ≃ Apart i) (hm : 2 ≤ m)
    (hr : 3 ≤ (gramMatrix ψ i).rank)
    (ih : ∀ (D : Fin m → ℕ) (φ : PureState D), Genuine φ → HasFiniteNS2Witness φ) :
    HasFiniteNS2Witness ψ := by
  apply original_state_from_high_rank_frame ψ hψ i hr
  intro φ p hφ hp h0 h3
  exact high_rank_schmidt_induction_step φ hφ i e hm p hp h0 h3 ih

end SingleCopyGisin
#print axioms SingleCopyGisin.high_rank_original_induction_step
