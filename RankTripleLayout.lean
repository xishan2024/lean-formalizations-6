module

public import RankReorderedBras

@[expose] public section

namespace SingleCopyGisin

theorem exists_front_embedding_layout {m n : ℕ} (f : Fin m ↪ Fin n) :
    ∃ e : Fin (m+(n-m)) ≃ Fin n,
      (∀ i : Fin m, e (Fin.castAdd (n-m) i) = f i) ∧
      (∀ j : Fin (n-m), e (Fin.natAdd m j) ∉ Set.range f) := by
  classical
  let S : Set (Fin n) := Set.range f
  let W : Fin m ≃ S := f.toEquivRange
  have hS : Fintype.card S = m := (Fintype.card_congr W).symm.trans (Fintype.card_fin _)
  have hC : Fintype.card (Sᶜ : Set (Fin n)) = n-m := by
    change Fintype.card {x : Fin n // ¬ x ∈ S} = _
    rw [Fintype.card_subtype_compl,Fintype.card_fin]
    exact congrArg (n - ·) hS
  let E : Fin (n-m) ≃ (Sᶜ : Set (Fin n)) :=
    Fintype.equivOfCardEq ((Fintype.card_fin _).trans hC.symm)
  refine ⟨finSumFinEquiv.symm.trans ((Equiv.sumCongr W E).trans (Equiv.Set.sumCompl S)),?_,?_⟩
  · intro i
    have hi : finSumFinEquiv.symm (Fin.castAdd (n-m) i) = Sum.inl i :=
      (Equiv.symm_apply_eq _).mpr (finSumFinEquiv_apply_left i).symm
    simp [hi,W]
    rfl
  · intro j
    have hj : finSumFinEquiv.symm (Fin.natAdd m j) = Sum.inr j :=
      (Equiv.symm_apply_eq _).mpr (finSumFinEquiv_apply_right j).symm
    simp only [Equiv.trans_apply,hj,Equiv.sumCongr_apply,Sum.map_inr,Equiv.Set.sumCompl_apply_inr]
    exact (E j).property

theorem exists_ordered_three_layout {n : ℕ} (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ e : Fin (3+(n-3)) ≃ Fin n,
      e (Fin.castAdd (n-3) (0 : Fin 3)) = a ∧
      e (Fin.castAdd (n-3) (1 : Fin 3)) = b ∧
      e (Fin.castAdd (n-3) (2 : Fin 3)) = c ∧
      (∀ j : Fin (n-3), e (Fin.natAdd 3 j) ≠ a ∧
        e (Fin.natAdd 3 j) ≠ b ∧ e (Fin.natAdd 3 j) ≠ c) := by
  let g : Fin 3 → Fin n := Fin.cons a (Fin.cons b (Fin.cons c Fin.elim0))
  have hg : Function.Injective g := by
    intro i j he
    fin_cases i <;> fin_cases j
    all_goals first | rfl | exact (hab he).elim | exact (hab he.symm).elim |
      exact (hac he).elim | exact (hac he.symm).elim |
      exact (hbc he).elim | exact (hbc he.symm).elim
  let f : Fin 3 ↪ Fin n := ⟨g,hg⟩
  obtain ⟨e,hfront,htail⟩ := exists_front_embedding_layout f
  refine ⟨e,hfront 0,hfront 1,hfront 2,?_⟩
  intro j
  exact ⟨fun h => htail j ⟨0,h.symm⟩,fun h => htail j ⟨1,h.symm⟩,
    fun h => htail j ⟨2,h.symm⟩⟩

#print axioms exists_ordered_three_layout
end SingleCopyGisin
