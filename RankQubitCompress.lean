module

public import RankTwoSupport

@[expose] public section

namespace SingleCopyGisin
open scoped BigOperators
open HighRank
variable {n : ℕ} {d : Fin n → ℕ}

def twoCoord (a b : Fin k) (t : Fin 2) : Fin k := if t = 0 then a else b

@[simp] theorem twoCoord_zero (a b : Fin k) : twoCoord a b 0 = a := by simp [twoCoord]
@[simp] theorem twoCoord_one (a b : Fin k) : twoCoord a b 1 = b := by simp [twoCoord]

theorem twoCoord_injective {a b : Fin k} (hab : a ≠ b) : Function.Injective (twoCoord a b) := by
  intro x y he
  fin_cases x <;> fin_cases y <;> simp_all [twoCoord]

theorem pairBasis_cross (a b : Fin k) (ab : a ≠ b) (W : Basis 2) (q z : Fin 2) :
    (∑ c, star ((pairBasis a b ab W).coef c (twoCoord a b q)) *
      (if c = twoCoord a b z then 1 else 0)) = star (W.coef z q) := by
  classical
  simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  have ca := congrFun (pairBasis_col_a a b ab W)
  have cb := congrFun (pairBasis_col_b a b ab W)
  fin_cases q <;> fin_cases z <;>
    simp [twoCoord,ca,cb,eq7Embed,ab.symm]

theorem pairBasis_off (a b : Fin k) (ab : a ≠ b) (W : Basis 2) (q : Fin k)
    (hq : ∀ c, twoCoord a b c ≠ q) (z : Fin 2) :
    (∑ c, star ((pairBasis a b ab W).coef c q) *
      (if c = twoCoord a b z then 1 else 0)) = 0 := by
  classical
  simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [congrFun (pairBasis_col_other a b ab W q
      (fun he => hq 0 (by simpa using he.symm)) (fun he => hq 1 (by simpa using he.symm))) _]
  simp [unitCoord,hq z]

/-- Compress a state supported exactly in two specified coordinate directions
per local site; basis measurements lift by padding the complement. -/
theorem qubits_of_two_coordinate_support
    (ψ : PureState d) (hψ : Genuine ψ) (a b : Word d) (hab : ∀ j, a j ≠ b j)
    (hzero : ∀ z : Word d, (∃ j, z j ≠ a j ∧ z j ≠ b j) → ψ.amp z = 0)
    (ih : ∀ φ : PureState (fun _ : Fin n => 2), Genuine φ → HasFiniteNS2Witness φ) :
    HasFiniteNS2Witness ψ := by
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
  exact hasFiniteNS2Witness_of_lifted_menus V hLift e R hre
    (fun j W => pairBasis (a j) (b j) (hab j) W)
    (fun j W q z => pairBasis_cross (a j) (b j) (hab j) W q z)
    (fun j W q hq z => pairBasis_off (a j) (b j) (hab j) W q hq z) (ih φ hg)

/-- If every one-party Schmidt rank is at most two, the arbitrary dimension
case genuinely reduces to the all-qubit theorem, on the original copy. -/
theorem all_local_rank_le_two_of_qubit_witness
    (ψ : PureState d) (hψ : Genuine ψ) (hn : 2 ≤ n)
    (hr : ∀ j, (gramMatrix ψ j).rank ≤ 2)
    (ih : ∀ φ : PureState (fun _ : Fin n => 2), Genuine φ → HasFiniteNS2Witness φ) :
    HasFiniteNS2Witness ψ := by
  classical
  let V := gramPhysicalBasis ψ
  let φ := toLocalCoordinates V ψ
  have hg : Genuine φ := genuine_of_compression ψ φ (fun i => (V i).coef)
    (fromLocalCoordinates V ψ) hψ
  choose a b hab hAB using fun j => rank_two_support_indices ψ j
    (genuine_local_dimension ψ hψ hn j) (hr j)
  apply witness_of_local_coordinates V ψ
  apply qubits_of_two_coordinate_support φ hg a b hab _ ih
  rintro z ⟨i,h1,h2⟩
  exact global_local_basis_zero_outside ψ i V rfl z (hAB i (z i) h1 h2)

end SingleCopyGisin
#print axioms SingleCopyGisin.all_local_rank_le_two_of_qubit_witness
