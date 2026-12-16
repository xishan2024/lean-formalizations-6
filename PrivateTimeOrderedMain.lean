module
public import PrivateTimeOrderedRemainder
public import PrivateTimeOrderedSuppression
public import PrivateTimeOrderedRankTwo
public import PrivateTimeOrderedBipartite
public import RankForwardReduction

@[expose] public section
namespace SingleCopyGisin.TimeOrdered
open scoped BigOperators
variable {n m : ℕ} {d : Fin n → ℕ}

theorem high_rank_ordered_induct_varying_menus
    (ψ : PureState d) (i : Fin n) (e : Fin m ≃ Apart i) (V : Basis (d i))
    (b : Fin (d i)) (h : 0 < contractionWeight ψ i (fun p => star (V.coef p b)))
    (k : Fin m → ℕ) (W : ∀ j, Fin (k j) → Basis (d (e j).val))
    (aRef : RWord d i)
    (hWitness : ¬ Nonempty (OrderInvariantK2
      (fun (x : Config (fun j : Fin m => Fin (k j))) (a : Word (reindexDims e d)) =>
        born (normalizedContraction ψ i e (fun p => star (V.coef p b)) h)
          (fun j => W j (x j)) a)))
    (hsmall : ∀ ε > 0,
      ∃ (X : Fin n → Type) (U : ∀ j, X j → Basis (d j)) (s : X i) (_ : U i s = V)
        (xRef : Config (fun j : Apart i => X j.val))
        (f : ∀ j : Fin m, Fin (k j) → X (e j).val) (_ : ∀ j t, U (e j).val (f j t) = W j t)
        (M : OrderInvariantK2 (fun (x : Config X) (a : Word d) => born ψ (fun j => U j (x j)) a)),
        (∑ a, singletonCutWeight M i s b xRef a) ≤ ε) :
    False := by
  classical
  let w := contractionWeight ψ i (fun p => star (V.coef p b))
  let φ := normalizedContraction ψ i e (fun p => star (V.coef p b)) h
  let Y := fun j : Fin m => Fin (k j)
  let A := fun j : Fin m => Fin (d (e j).val)
  let T := TableCoord Y A
  let K := {q : T → ℝ | Nonempty (OrderInvariantK2 (fun (y : Config Y) (a : Config A) => q (y,a)))}
  let P : T → ℝ := fun t => born φ (fun j => W j (t.1 j)) t.2
  have hP : P ∈ K := by
    apply FiniteModels.mem_closed_of_arbitrarily_small_remainder K
      (compact_orderInvariantK2_tables Y A (fun j => aRef (e j))).isClosed P
    intro u
    let δ : ℝ := 1 / ((u : ℝ)+2)
    have hd : 0 < δ := by dsimp [δ]; positivity
    have hd' : δ < 1 := (div_lt_iff₀ (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) u])
    have hb : δ ≤ 1/((u : ℝ)+1) := one_div_le_one_div_of_le (by positivity) (by linarith)
    obtain ⟨X,U,s,hs,xRef,f,hW,M,hM⟩ := hsmall (w*δ) (mul_pos h hd)
    have hnorm : 0 < contractionWeight ψ i (fun p => star ((U i s).coef p b)) := by
      rw [hs]
      exact h
    have bornId (x : Config (fun j : Apart i => X j.val)) (a : RWord d i) :
        born ψ (fun j => U j (joinAt i s x j)) (joinAt i b a) =
         w * born φ (fun j => U (e j).val (x (e j))) (fun j => a (e j)) := by
      rw [joined_born_eq_conditioned ψ i e U s b x a hnorm]
      simp only [hs,w,φ]
    have total (x : Config (fun j : Apart i => X j.val)) :
        ∑ a : RWord d i, born ψ (fun j => U j (joinAt i s x j)) (joinAt i b a) = w := by
      simp_rw [bornId x]
      rw [← Finset.mul_sum]
      change w * (∑ a : RWord d i, born φ (fun j => U (e j).val (x (e j)))
          ((restWordEquiv e d).symm a)) = w
      rw [(restWordEquiv e d).symm.sum_comp,born_sum_eq_one_rank,mul_one]
    obtain ⟨q,⟨model⟩,hDist⟩ := M.condition_close i s b xRef aRef w δ h hd' total hM
    let q' : T → ℝ := fun t => q
        (reindexConfig (fun j : Apart i => X j.val) e (fun j => f j (t.1 j)))
        (reindexConfig (fun j : Apart i => Fin (d j.val)) e t.2)
    refine ⟨q',⟨(model.reindexParties e).pullbackMenu f⟩,fun t => ?_⟩
    have H := hDist (reindexConfig (fun j : Apart i => X j.val) e (fun j => f j (t.1 j)))
        (reindexConfig (fun j : Apart i => Fin (d j.val)) e t.2)
    rw [bornId] at H
    simp only [reindexConfig,Equiv.piCongrLeft_apply_apply,hW] at H
    rw [mul_div_cancel_left₀ _ h.ne'] at H
    change |q' t - P t| ≤ _
    rw [abs_sub_comm]
    exact H.trans hb
  exact hWitness hP

theorem ordered_state_from_high_rank_frame (ψ : PureState d) (hψ : Genuine ψ)
    (i : Fin n) (hr : 3 ≤ (gramMatrix ψ i).rank)
    (solve : ∀ (φ : PureState d) (p : Fin (d i) → ℝ), Genuine φ →
      (∀ a b, onePartyGram φ i a b = if a = b then (p a : ℂ) else 0) →
      (∀ a, 0 ≤ p a) →
      (∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ 0 < p a ∧ 0 < p b ∧ 0 < p c) →
      HasFiniteOrderInvariantK2Witness φ) : HasFiniteOrderInvariantK2Witness ψ := by
  let V := onlyLocalBasis i (gramPhysicalBasis ψ i)
  let φ := toLocalCoordinates V ψ
  have hg : Genuine φ := genuine_of_compression ψ φ (fun i => (V i).coef)
    (fromLocalCoordinates V ψ) hψ
  exact ordered_witness_of_local_coordinates V ψ (solve φ (gramEigenvalues ψ i) hg
    (gram_local_schmidt ψ i) (gramEigenvalues_nonneg ψ i)
    (gram_rank_three_has_three_positive ψ i hr))

theorem high_rank_ordered_schmidt_induction_step (ψ : PureState d) (hψ : Genuine ψ)
    (i : Fin n) (e : Fin m ≃ Apart i) (hm : 2 ≤ m)
    (p : Fin (d i) → ℝ)
    (hp : ∀ k l, onePartyGram ψ i k l = if k = l then (p k : ℂ) else 0)
    (h₀ : ∀ j, 0 ≤ p j)
    (h3 : ∃ a b c : Fin (d i), a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ 0 < p a ∧ 0 < p b ∧ 0 < p c)
    (ih : ∀ (D : Fin m → ℕ) (φ : PureState D), Genuine φ → HasFiniteOrderInvariantK2Witness φ) :
    HasFiniteOrderInvariantK2Witness ψ := by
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
  apply high_rank_ordered_induct_varying_menus ψ i e U a hpos k W aRef hW
  intro ε hε
  obtain ⟨T,hT⟩ := tests ε hε
  obtain ⟨S,hS,u,hu',xRef,M,hM⟩ := exists_ordered_common_menu_small_singleton ψ hn i e pref
    defx aRef U a hu T ε hT
  refine ⟨(fun j => {b : Basis (d j) // b ∈ S j}), (fun _ b => b.val),u,hu',xRef,
    (fun j t => ⟨W j t,hS _ (hmem j t)⟩),(fun _ _ => rfl),M,hM⟩

theorem high_rank_ordered_induction_step (ψ : PureState d) (hψ : Genuine ψ)
    (i : Fin n) (e : Fin m ≃ Apart i) (hm : 2 ≤ m)
    (hr : 3 ≤ (gramMatrix ψ i).rank)
    (ih : ∀ (D : Fin m → ℕ) (φ : PureState D), Genuine φ → HasFiniteOrderInvariantK2Witness φ) :
    HasFiniteOrderInvariantK2Witness ψ := by
  apply ordered_state_from_high_rank_frame ψ hψ i hr
  intro φ p hφ hp h0 h3
  exact high_rank_ordered_schmidt_induction_step φ hφ i e hm p hp h0 h3 ih

theorem ordered_multi_party_from_bipartite_and_qubits
    (base : ∀ (d : Fin 2 → ℕ) (ψ : PureState d),
      Genuine ψ → HasFiniteOrderInvariantK2Witness ψ)
    (qubits : ∀ n, 3 ≤ n →
      ∀ ψ : PureState (fun _ : Fin n => 2), Genuine ψ → HasFiniteOrderInvariantK2Witness ψ) :
    ∀ n, 2 ≤ n → ∀ (d : Fin n → ℕ) (ψ : PureState d), Genuine ψ → HasFiniteOrderInvariantK2Witness ψ := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn d ψ hψ
    by_cases h₂ : n = 2
    · subst n
      exact base d ψ hψ
    · have h₃ : 3 ≤ n := by omega
      by_cases h : ∀ j, (gramMatrix ψ j).rank ≤ 2
      · exact all_local_rank_le_two_of_qubit_ordered_witness ψ hψ hn h (qubits n h₃)
      · push_neg at h
        obtain ⟨i,hi⟩ := h
        cases n with
        | zero => omega
        | succ k =>
          exact high_rank_ordered_induction_step ψ hψ i (finSuccAboveEquiv i)
            (by omega) (by omega) (ih k (by omega) (by omega))


/-- Single-copy finite local projective measurements distinguish genuine
pure-state entanglement from all order-invariant K₂ correlations, including
the T₂ and NS₂ subclasses. No claim is made about unrestricted K₂/T₂. -/
theorem orderInvariant_gisin : ∀ (n : ℕ), 2 ≤ n →
    ∀ (d : Fin n → ℕ) (ψ : PureState d), Genuine ψ ↔ HasFiniteOrderInvariantK2Witness ψ := by
  intro n hn d ψ
  exact ⟨ordered_multi_party_from_bipartite_and_qubits
    (fun _ => bipartite_orderInvariantK2_projective_witness) qubit_ordered_witness n hn d ψ,
    genuine_of_finite_orderInvariantK2_witness ψ⟩

#print axioms orderInvariant_gisin
end SingleCopyGisin.TimeOrdered
