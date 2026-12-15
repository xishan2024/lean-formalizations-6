module

public import RankPhysicalCrossed

@[expose] public section

namespace SingleCopyGisin
open scoped BigOperators
variable {ks : List ℕ} {L : Type} [Fintype L]

theorem labelled_mass_domination_on_leaves
    (T : LocalProjectiveTree ks) (tag : LocalWord ks → Bool)
    (E : L → Prop) [DecidablePred E] (w : L → ℝ)
    (Q : L → LocalBasisTuple ks → LocalWord ks → ℝ) (p : LocalWord ks → ℝ)
    (h : ∀ a, (∑ l, if E l then w l * Q l (T.freeze a) a else 0) ≤ p a) :
    (∑ l, if E l then w l * labelledTableMass T tag (Q l) else 0) ≤
      ∑ a, if tag a then p a else 0 := by
  classical
  calc
    _ = ∑ a, if tag a then (∑ l, if E l then w l * Q l (T.freeze a) a else 0) else 0 := by
      unfold labelledTableMass
      trans ∑ l : L, ∑ a : LocalWord ks,
          if tag a then (if E l then w l * Q l (T.freeze a) a else 0) else 0
      · apply Finset.sum_congr rfl
        intro l _
        by_cases he : E l <;> simp [he,Finset.mul_sum,mul_ite]
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a _
        cases ha : tag a <;> simp [ha]
    _ ≤ _ := Finset.sum_le_sum (fun a _ => by cases ha : tag a <;> simp [ha,h])

/-- Eq. (13) on an actual finite family of local settings. The only Born
dominance entries needed are the frozen leaves of the particular test. -/
theorem singleton_overlap_from_finite_frozen_leaves
    (T : LocalProjectiveTree ks) (tag : LocalWord ks → Bool)
    (E F : L → Prop) [DecidablePred E] [DecidablePred F]
    (w : L → ℝ) (hw : ∀ l, 0 ≤ w l)
    (Q : L → LocalBasisTuple ks → LocalWord ks → ℝ)
    (hQ : ∀ l, PrefixNoSignalling (Q l) 1) (hn : ∀ l U a, 0 ≤ Q l U a)
    (p q : LocalWord ks → ℝ)
    (hp : ∀ a, (∑ l, if E l then w l * Q l (T.freeze a) a else 0) ≤ p a)
    (hq : ∀ a, (∑ l, if F l then w l * Q l (T.freeze a) a else 0) ≤ q a) :
    (∑ l, if E l ∧ F l then w l else 0) ≤
      (∑ a, if tag a then p a else 0) + (∑ a, if tag a then 0 else q a) := by
  classical
  let f l := labelledTableMass T tag (Q l)
  have hp₀ (l : L) : 0 ≤ f l := by
    unfold f labelledTableMass
    exact Finset.sum_nonneg (fun a _ => by split; exact hn _ _ _; exact le_rfl)
  have hpc (l : L) : 1-f l = labelledTableMass T (fun a => !tag a) (Q l) := by
    rw [labelledTableMass_complement T tag (Q l) (hQ l)]
    unfold labelledTableMass
    apply Finset.sum_congr rfl
    intro a _
    cases ha : tag a <;> simp [ha]
  have hf (l : L) : f l ≤ 1 := by
    apply sub_nonneg.mp
    rw [hpc]
    unfold labelledTableMass
    exact Finset.sum_nonneg (fun a _ => by split; exact hn _ _ _; exact le_rfl)
  have he := labelled_mass_domination_on_leaves T tag E w Q p hp
  have hz := labelled_mass_domination_on_leaves T (fun a => !tag a) F w Q q hq
  have H : (∑ a, if !tag a then q a else 0) = ∑ a, if tag a then 0 else q a := by
    apply Finset.sum_congr rfl
    intro a _
    cases ha : tag a <;> simp [ha]
  rw [H] at hz
  have hh := overlap_le_cross_mass E F w f hw hp₀ hf
  simp only [Finset.sum_add_distrib,hpc] at hh
  exact hh.trans (add_le_add he hz)

variable {n m : ℕ} {d : Fin n → ℕ}

/-- For two physical local outcomes, all tests witnessing the overlap bound
are ordinary finite projective settings on the unmodified original state. -/
theorem exist_original_crossed_tests
    (ψ : PureState d) (i : Fin n) (e : Fin m ≃ Apart i)
    (U V : Basis (d i)) (a b : Fin (d i))
    (hn : tensorInner (physicalRestAmp ψ i e U a) (physicalRestAmp ψ i e U a) ≠ 0) :
    ∃ (T : LocalProjectiveTree (dimensionsInOrder (reindexDims e d)))
      (tag : LocalWord (dimensionsInOrder (reindexDims e d)) → Bool),
      let s := physicalRestAmp ψ i e U a
      let y := physicalRestAmp ψ i e V b
      let p := fun l => born ψ
        (joinAt i U (reindexConfig (fun j : Apart i => Basis (d j.val)) e
          (rankBasisConfig (reindexDims e d) (T.freeze l))))
        (joinAt i a (restWordEquiv e d ((rankWordEquiv (reindexDims e d)).symm l)))
      let q := fun l => born ψ
        (joinAt i V (reindexConfig (fun j : Apart i => Basis (d j.val)) e
          (rankBasisConfig (reindexDims e d) (T.freeze l))))
        (joinAt i b (restWordEquiv e d ((rankWordEquiv (reindexDims e d)).symm l)))
      (∑ l, if tag l then p l else 0) = 0 ∧
        (∑ l, if tag l then 0 else q l) =
          ‖tensorInner s y / tensorInner s s‖^2 * ∑ z, ‖s z‖^2 := by
  obtain ⟨T,tag,hp,hq⟩ := exists_fixed_menu_crossed_born
    (physicalRestAmp ψ i e U a) (physicalRestAmp ψ i e V b) hn
  refine ⟨T,tag,?_⟩
  simp only [fixedBorn_physical_rest] at hp hq
  exact ⟨hp,hq⟩

end SingleCopyGisin
#print axioms SingleCopyGisin.singleton_overlap_from_finite_frozen_leaves
#print axioms SingleCopyGisin.exist_original_crossed_tests
