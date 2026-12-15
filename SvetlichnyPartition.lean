module

public import SvetlichnyCellMass

@[expose] public section

namespace SingleCopyGisin.Svetlichny.Sphere
open scoped BigOperators
noncomputable section

theorem restrict_mass {R : Type} [Fintype R] (w : R → ℝ) (hw : ∀ i, 0 < w i)
    (T : Finset R) (K : ℝ) (hk : 0 < K) (hl : 1 ≤ K*∑ i ∈ T, w i) :
    ∃ q : R → ℝ, (∑ i, q i = 1) ∧ (∀ i, 0 ≤ q i) ∧ (∀ i, q i ≤ K*w i) ∧
      ∀ i, q i ≠ 0 → i ∈ T := by
  classical
  let c := ∑ i ∈ T, w i
  have hc : 0 < c := pos_of_mul_pos_right (zero_lt_one.trans_le hl) hk.le
  refine ⟨fun i => if i ∈ T then w i / c else 0,?_,?_,?_,?_⟩
  · rw [← Finset.sum_filter]
    simp only [Finset.filter_mem_eq_inter,Finset.univ_inter,← Finset.sum_div]
    exact div_self hc.ne'
  · intro i
    dsimp only
    split
    · exact div_nonneg (hw _).le hc.le
    exact le_rfl
  · intro i
    dsimp only
    split
    · rw [div_le_iff₀ hc]
      linarith [mul_le_mul_of_nonneg_right hl (hw i).le]
    exact mul_nonneg hk.le (hw _).le
  intro i hi
  exact by_contra fun h => hi (ite_eq_right h)

theorem tiling {a : ℝ} (P : Packing square a) (ha : 0 < a) (hs : a ≤ 1/10^20)
    (hd : 160*a ≤ displacement^2) {w : P.points → ℝ} (hw : ∑ i, w i = 1)
    (hl : Rotation.Lower (windows P ha) w) :
    ∃ m, Nonempty (Tiling w (domain P) m) := by
  classical
  obtain ⟨C⟩ := packing coarse_pos
  let E := Fintype.equivFin C.points
  choose cell hn hc using fun r : P.points => nearest C r.val
  choose b hb using fun i : C.points => show ∃ z : Sphere, dot i.val.val z.val = 0 from by
    obtain ⟨z,h,_⟩ := perpendicular i.val i.val
    exact ⟨z,h⟩
  have hp := weights_pos P ha hl
  choose e et en eb es using fun j => restrict_mass w hp _
    sizeBound (by norm_num [sizeBound]) (cell_mass P ha C hl hs cell hc j)
  choose h ht hnn hb' hsup using fun j => restrict_mass w hp _
    2000000 (by norm_num) (cap_mass P ha hl hs (b j))
  let A : Partition w (Fin (Fintype.card C.points)) sizeBound :=
    { cell := fun r => E (cell r)
      e := fun i => e (E.symm i)
      total := fun i => et _
      support := by
        intro i r hne
        by_contra h
        have he := (Finset.mem_filter.mp (es _ _ h)).2
        exact hne (by rw [he,E.apply_symm_apply])
      nonneg := fun _ => en _
      nonnegative := fun r => (hp r).le
      sum := hw
      norm := fun _ => eb _
      large := by norm_num [sizeBound] }
  refine ⟨_,⟨{
    toPartition := A
    z := fun i => (E.symm i).val.val
    b := fun i => (b (E.symm i)).val
    h := fun i => h (E.symm i)
    card := by rw [Fintype.card_fin]; exact count C
    unit := fun i => (E.symm i).val.property
    unit_b := fun i => (b (E.symm i)).property
    orthogonal := fun i => hb _
    cap_nonneg := fun i => hnn _
    cap_total := fun i => ht _
    cap_bound := fun i => hb' _
    cap := ?_
    near := ?_
    close := ?_
    five := ?_ }⟩⟩
  · intro i r v hv hg
    have he := (Finset.mem_filter.mp (hsup (E.symm i) r hg)).2
    rw [symm] at he
    have hh : distSq (b (E.symm i)).val v ≤
        2*square (b (E.symm i)) r.val + 2*distSq r.val.val v := by
      have h : 0 ≤ ∑ j, ((b (E.symm i)).val j-2*r.val.val j+v j)^2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      simp only [distSq,square,Fin.sum_univ_three] at *
      linarith
    unfold domain at hv
    exact hh.trans (by linarith)
  · intro r v hv
    simp only [A,E.symm_apply_apply]
    have hh : distSq (cell r).val.val v ≤ 2*square (cell r).val r.val +
        2*distSq r.val.val v := by
      have h : 0 ≤ ∑ j, ((cell r).val.val j-2*r.val.val j+v j)^2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      simp only [distSq,square,Fin.sum_univ_three] at *
      linarith
    have he := hn r
    unfold domain at hv
    unfold coarse at he
    unfold radius
    exact hh.trans (by linarith)
  · intro r v u hv hu j
    have hx (z) (hz : domain P r z) : (r.val.val j-z j)^2 ≤ 40*a :=
      (Finset.single_le_sum (f := fun i => (r.val.val i-z i)^2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ j)).trans hz
    apply abs_le_of_sq_le_sq _ (by unfold displacement; positivity)
    exact le_trans (b := 160*a) (by linarith [hx v hv,hx u hu,sq_nonneg (2*r.val.val j-v j-u j)]) hd
  · intro i j
    obtain ⟨s,h₁,h₂⟩ := bridges C (E.symm i).val (E.symm j).val
    refine ⟨fun t => E (s t),?_,?_⟩
    · simpa only [E.symm_apply_apply] using h₁
    · simpa only [E.symm_apply_apply,square] using h₂

end
end SingleCopyGisin.Svetlichny.Sphere
