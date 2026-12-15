module

public import SvetlichnyBridges

@[expose] public section

namespace SingleCopyGisin.Svetlichny.Sphere
open scoped BigOperators
noncomputable section

variable {a : ℝ} (P : Packing square a) (ha : 0 < a)
variable {w : P.points → ℝ}

theorem weights_pos (hl : Rotation.Lower (windows P ha) w) (i : P.points) : 0 < w i := by
  obtain ⟨k,hk⟩ := exists_nat_gt (13/a+1)
  have h : 0 < k := by exact_mod_cast (lt_trans (by positivity) hk : (0:ℝ) < k)
  have ht : 13/(k:ℝ)^2 ≤ a := by
    rw [div_le_iff₀ (by positivity)]
    have he := (div_lt_iff₀ ha).mp (show 13/a < (k:ℝ) by linarith)
    have h₁ : (1:ℝ) ≤ k := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_left (show (k:ℝ) ≤ (k:ℝ)^2 by nlinarith) ha.le]
  let c := (Fintype.card P.points:ℝ)
  have hc : 0 < c := by
    let _ := P.nonempty.to_subtype
    exact Nat.cast_pos.mpr (Fintype.card_pos (α := P.points))
  have hb : 0 < a/(c*(2*a)) := by positivity
  have hs := hl k h i.val {i} (a/(c*(2*a))) (by
    intro x hx
    rw [Finset.sum_singleton]
    show a/(c*(2*a)) ≤ tent P i x.val / norming P x.val
    have hg : a ≤ tent P i x.val := by
      unfold tent
      apply le_trans _ (le_max_left _ _)
      rw [symm] at hx
      exact le_sub_iff_add_le.mpr (by change a + square i.val x ≤ _; linarith)
    exact div_le_div₀ (tent_nn P i _) hg (ha.trans_le (den_lower P ha x)) (den_upper P ha x))
  rw [Finset.sum_singleton] at hs
  exact pos_of_mul_pos_right (hb.trans_le hs) (by positivity)

theorem region_mass (hl : Rotation.Lower (windows P ha) w) (T : Finset P.points)
    (z : Sphere) {k : ℕ} (hk : 0 < k)
    (h : ∀ i : P.points, square i.val z ≤ 4*a+26/(k:ℝ)^2 → i ∈ T) :
    1 ≤ (Fintype.card (Tag k):ℝ) * ∑ i ∈ T, w i := by
  apply hl k hk z T 1
  intro x hx
  refine ((windows P ha).total x.val x.property).symm.trans_le ?_
  apply le_of_eq
  symm
  apply Finset.sum_subset (Finset.subset_univ T)
  intro i _ hi
  have h₂ : 2*a ≤ square i.val x := by
    by_contra! h'
    apply hi
    apply h
    simp only [div_eq_mul_inv] at hx ⊢
    linarith [triangle i.val x z]
  change max (2*a-square i.val x) 0 / norming P x.val = 0
  rw [max_eq_right (sub_nonpos.mpr h₂),zero_div]

variable (C : Packing square coarse)

theorem count : (Fintype.card C.points:ℝ) ≤ sizeBound := by
  have hinj : Function.Injective (fun i : C.points => tag 200000000 i.val) := by
    intro i j h
    apply Subtype.ext
    by_contra hn
    have hi := C.spaced i.val i.property j.val j.property hn
    have hh := hi.trans (tag_distance (by decide : 0 < 200000000) h)
    norm_num [coarse] at hh
  have h := Fintype.card_le_of_injective _ hinj
  rw [tag_card] at h
  exact (Nat.cast_le.mpr h).trans (by norm_num [sizeBound])

theorem nearest (x : Sphere) : ∃ i : C.points, square i.val x ≤ coarse ∧
    ∀ j : C.points, square j.val x ≤ 9/10^16 → i = j := by
  classical
  let _ := C.nonempty.to_subtype
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ (fun i : C.points => square i.val x)
    Finset.univ_nonempty
  obtain ⟨j,hj⟩ := C.covers symm refl coarse_pos x
  rw [symm] at hj
  refine ⟨i,(hi j (Finset.mem_univ _)).trans hj.le,?_⟩
  intro j h
  apply Subtype.ext
  by_contra hn
  have hh := C.spaced i i.property j j.property hn
  have ht := hi j (Finset.mem_univ _)
  have hq := triangle i.val x j.val
  rw [symm x j.val] at hq
  unfold coarse at hh
  linarith

theorem cell_mass (hl : Rotation.Lower (windows P ha) w) (hsmall : a ≤ 1/10^20)
    (cell : P.points → C.points)
    (hcell : ∀ (i : P.points) (j : C.points), square j.val i.val ≤ 9/10^16 → cell i = j)
    (j : C.points) [DecidableEq C.points] :
    1 ≤ sizeBound * ∑ i ∈ Finset.univ.filter (fun i => cell i = j), w i := by
  let T := Finset.univ.filter (fun i => cell i = j)
  have hs (i : P.points) (hi : square i.val j.val ≤ 4*a+26/(200000000:ℝ)^2) : i ∈ T := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,hcell _ _ (by rw [symm]; linarith)⟩
  have hh := region_mass P ha hl T j.val (by decide : 0 < 200000000) (by push_cast; exact hs)
  rw [tag_card] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (by norm_num [sizeBound])
    (Finset.sum_nonneg fun i _ => (weights_pos P ha hl i).le))

theorem cap_mass (hl : Rotation.Lower (windows P ha) w) (hsmall : a ≤ 1/10^20)
    (z : Sphere) :
    1 ≤ 2000000 * ∑ i ∈ Finset.univ.filter (fun i : P.points => square i.val z ≤ 1/2500), w i := by
  let T := Finset.univ.filter (fun i : P.points => square i.val z ≤ 1/2500)
  have hh := region_mass P ha hl T z (by decide : 0 < 260)
    (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,by push_cast at hi; linarith⟩)
  rw [tag_card] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (by norm_num)
    (Finset.sum_nonneg fun i _ => (weights_pos P ha hl i).le))

end
end SingleCopyGisin.Svetlichny.Sphere
