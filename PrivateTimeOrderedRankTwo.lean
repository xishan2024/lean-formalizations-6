module
public import PrivateTimeOrderedCoarse
public import PrivateTimeOrderedGHZ
public import PrivateTimeOrderedNonD
public import RankAllDWitness

@[expose] public section
namespace SingleCopyGisin.TimeOrdered
open scoped BigOperators
section Padding
variable {I : Type} [Fintype I] [DecidableEq I]
variable {X A B : I → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
theorem not_ordered_of_zero_padding {q : ∀ i, A i → B i}
    (embed : Config B → Config A) (hqe : ∀ b, mapOutcome q (embed b) = b)
    (p : Config X → Config A → ℝ)
    (h0 : ∀ x a, a ≠ embed (mapOutcome q a) → p x a = 0)
    (h : ¬ Nonempty (OrderInvariantK2 (fun x b => p x (embed b)))) :
    ¬ Nonempty (OrderInvariantK2 p) := by
  rintro ⟨hP⟩
  apply h
  have he : coarseProb q p = fun x b => p x (embed b) :=
    funext fun x => funext fun b => coarseProb_eq_of_padding embed hqe p h0 x b
  exact ⟨he ▸ hP.coarse q⟩
end Padding

variable {n : ℕ} {d k : Fin n → ℕ}


theorem hasFiniteOrderedWitness_of_lifted_menus {ψ : PureState d} {φ : PureState k}
    (V : (i : Fin n) → Fin (d i) → Fin (k i) → ℂ)
    (hψ : ψ.amp = liftTensor V φ.amp)
    (e : ∀ i, Fin (k i) → Fin (d i)) (r : ∀ i, Fin (d i) → Fin (k i))
    (hre : ∀ i b, r i (e i b) = b)
    (lift : ∀ i, Basis (k i) → Basis (d i))
    (cross : ∀ i W b a,
      (∑ z : Fin (d i), star ((lift i W).coef z (e i b)) * V i z a) =
        star (W.coef a b))
    (off : ∀ i W b, (∀ c, e i c ≠ b) → ∀ a,
      (∑ z : Fin (d i), star ((lift i W).coef z b) * V i z a) = 0)
    (h : HasFiniteOrderInvariantK2Witness φ) : HasFiniteOrderInvariantK2Witness ψ := by
  classical
  obtain ⟨m,hm,W,hW⟩ := h
  let E : Word k → Word d := fun a i => e i (a i)
  let P : Config (fun i : Fin n => Fin (m i)) → Word d → ℝ :=
    fun x b => born ψ (fun i => lift i (W i (x i))) b
  refine ⟨m,hm,fun i x => lift i (W i x),?_⟩
  change ¬ Nonempty (OrderInvariantK2 P)
  refine not_ordered_of_zero_padding (q := r) E ?_ P ?_ ?_
  · intro a
    funext i
    exact hre i (a i)
  · intro x b hb
    have hh : ∃ j, b j ≠ e j (r j (b j)) := by
      by_contra! H
      exact hb (funext H)
    obtain ⟨j,hj⟩ := hh
    have joff : ∀ c, e j c ≠ b j := by
      intro c E
      apply hj
      rw [← E,hre]
    exact born_lift_eq_zero_off_support V hψ _ b j (off j _ _ joff)
  · have he : (fun x b => P x (E b)) =
        (fun (x : Config (fun i : Fin n => Fin (m i))) (b : Word k) =>
          born φ (fun i => W i (x i)) b) := by
      funext x b
      exact born_lift_eq_on_support V hψ _ _ e (fun i => cross i _) b
    rw [he]
    exact hW


theorem ordered_witness_of_local_basis_change (V : (i : Fin n) → Basis (d i))
    (ψ φ : PureState d) (hψ : ψ.amp = liftTensor (fun i => (V i).coef) φ.amp)
    (hφ : HasFiniteOrderInvariantK2Witness φ) : HasFiniteOrderInvariantK2Witness ψ := by
  refine hasFiniteOrderedWitness_of_lifted_menus (fun i => (V i).coef) hψ
    (fun _ => id) (fun _ => id) (fun _ _ => rfl) (fun i W => basisComp (V i) W) ?_ ?_ hφ
  · intro i W b a
    exact basis_cross_comp (V i) W b a
  · intro i W b hh
    exact False.elim (hh b rfl)


theorem ordered_witness_of_local_coordinates (V : (i : Fin n) → Basis (d i)) (ψ : PureState d)
    (h : HasFiniteOrderInvariantK2Witness (toLocalCoordinates V ψ)) : HasFiniteOrderInvariantK2Witness ψ :=
  ordered_witness_of_local_basis_change V _ _ (fromLocalCoordinates V ψ) h


theorem qubits_ordered_of_two_coordinate_support
    (ψ : PureState d) (hψ : Genuine ψ) (a b : Word d) (hab : ∀ j, a j ≠ b j)
    (hzero : ∀ z : Word d, (∃ j, z j ≠ a j ∧ z j ≠ b j) → ψ.amp z = 0)
    (ih : ∀ φ : PureState (fun _ : Fin n => 2), Genuine φ → HasFiniteOrderInvariantK2Witness φ) :
    HasFiniteOrderInvariantK2Witness ψ := by
  classical
  let e (j : Fin n) := twoCoord (a j) (b j)
  let R (j : Fin n) (x : Fin (d j)) : Fin 2 := if x = a j then 0 else 1
  let E (v : Word (fun _ : Fin n => 2)) : Word d := fun j => e j (v j)
  have hE : Function.Injective E := by
    intro x y h
    funext j
    exact twoCoord_injective (hab j) (congrFun h j)
  have hre (j : Fin n) (v : Fin 2) : R j (e j v) = v := by
    fin_cases v <;> simp [e,R,(hab j).symm]
  have hmatch (z : Word d) (j : Fin n) (hz : z j = a j ∨ z j = b j) :
      e j (R j (z j)) = z j := by
    rcases hz with hz | hz
    · simp [hz,R,e]
    · simp [hz,R,e,(hab j).symm]
  have hnon (z : Word d) (hz : z ∉ Finset.univ.image E) : ψ.amp z = 0 := by
    apply hzero
    by_contra! H
    apply hz
    refine Finset.mem_image.mpr ⟨fun j => R j (z j),Finset.mem_univ _,?_⟩
    funext j
    exact hmatch _ _ (by rcases em (z j = a j) with h | h; exact Or.inl h; exact Or.inr (H j h))
  let φ : PureState (fun _ : Fin n => 2) :=
    { amp := fun v => ψ.amp (E v)
      norm_one := by
        rw [← Finset.sum_image (s := (Finset.univ : Finset (Word (fun _ : Fin n => 2))))
          (g := E) (f := fun z : Word d => ‖ψ.amp z‖^2) (fun x _ y _ hh => hE hh)]
        rw [Finset.sum_subset (Finset.subset_univ _) (fun z _ hz => by simp [hnon z hz])]
        exact ψ.norm_one }
  let V (j : Fin n) (x : Fin (d j)) (q : Fin 2) : ℂ := if x = e j q then 1 else 0
  have hLift : ψ.amp = liftTensor V φ.amp := by
    funext z
    by_cases H : z ∈ Finset.univ.image E
    · obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp H
      unfold liftTensor
      rw [Finset.sum_eq_single v]
      · simp [E,V,φ]
      · intro q _ hq
        have hne : ∃ i, E v i ≠ e i (q i) := by
          by_contra hh
          push_neg at hh
          exact hq (hE (funext hh)).symm
        obtain ⟨i,hi⟩ := hne
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi),zero_mul]
      · simp
    · rw [hnon z H]
      unfold liftTensor
      symm
      apply Finset.sum_eq_zero
      intro v _
      have hne : ∃ i, z i ≠ e i (v i) := by
        by_contra hh
        push_neg at hh
        exact H (Finset.mem_image.mpr ⟨v,Finset.mem_univ _,(funext hh).symm⟩)
      obtain ⟨i,hi⟩ := hne
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi),zero_mul]
  have hg := genuine_of_compression ψ φ V hLift hψ
  exact hasFiniteOrderedWitness_of_lifted_menus V hLift e R hre
    (fun j W => pairBasis (a j) (b j) (hab j) W)
    (fun j W q z => pairBasis_cross (a j) (b j) (hab j) W q z)
    (fun j W q hq z => pairBasis_off (a j) (b j) (hab j) W q hq z) (ih φ hg)

/-- If every one-party Schmidt rank is at most two, the arbitrary dimension
case genuinely reduces to the all-qubit theorem, on the original copy. -/
theorem all_local_rank_le_two_of_qubit_ordered_witness
    (ψ : PureState d) (hψ : Genuine ψ) (hn : 2 ≤ n)
    (hr : ∀ j, (gramMatrix ψ j).rank ≤ 2)
    (ih : ∀ φ : PureState (fun _ : Fin n => 2), Genuine φ → HasFiniteOrderInvariantK2Witness φ) :
    HasFiniteOrderInvariantK2Witness ψ := by
  classical
  let V := gramPhysicalBasis ψ
  let φ := toLocalCoordinates V ψ
  have hg : Genuine φ := genuine_of_compression ψ φ (fun i => (V i).coef)
    (fromLocalCoordinates V ψ) hψ
  choose a b hab hAB using fun j => rank_two_support_indices ψ j
    (genuine_local_dimension ψ hψ hn j) (hr j)
  apply ordered_witness_of_local_coordinates V ψ
  apply qubits_ordered_of_two_coordinate_support φ hg a b hab _ ih
  rintro z ⟨i,h1,h2⟩
  exact global_local_basis_zero_outside ψ i V rfl z (hAB i (z i) h1 h2)


theorem allD_ordered_projective_witness_of_ghz {n : ℕ} (hn : 3 ≤ n)
    (ψ : PureState (fun _ : Fin n => 2)) (hψ : Genuine ψ) (a : Fin n)
    (hd : ∀ j, j ≠ a → PairD ψ a j)
    (ghz : ∀ (φ : PureState (fun _ : Fin n => 2)) (α β : ℂ), α ≠ 0 → β ≠ 0 →
      (∀ z, φ.amp z =
        (if z = (fun _ => 0) then α else 0) + (if z = (fun _ => 1) then β else 0)) →
      HasFiniteOrderInvariantK2Witness φ) : HasFiniteOrderInvariantK2Witness ψ := by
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
  apply ordered_witness_of_local_coordinates V ψ
  exact ghz φ α β hα hβ hV


theorem qubit_ordered_witness (n : ℕ) (hn : 3 ≤ n)
    (ψ : QubitState n) (hψ : Genuine ψ) : HasFiniteOrderInvariantK2Witness ψ := by
  by_cases H : ∃ a b : Fin n, a ≠ b ∧ ¬ PairD ψ a b
  · exact qubit_nonD_ordered_witness n hn ψ hψ H
  · let a : Fin n := ⟨0,by omega⟩
    have hd (j : Fin n) (hj : j ≠ a) : PairD ψ a j := by
      by_contra h
      exact H ⟨a,j,hj.symm,h⟩
    apply allD_ordered_projective_witness_of_ghz hn ψ hψ a hd
    intro φ α β hα hβ h
    apply ghz_aligned_has_finite_ordered_witness hn φ α β hα hβ
    intro z
    simpa only [GHZ.amp] using h z

#print axioms qubit_ordered_witness
#print axioms all_local_rank_le_two_of_qubit_ordered_witness
end SingleCopyGisin.TimeOrdered
