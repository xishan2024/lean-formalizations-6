module

public import SvetlichnyAreas

@[expose] public section

namespace SingleCopyGisin.Svetlichny.Sphere
open scoped BigOperators
noncomputable section

def coarse : ℝ := 4/10^15

theorem coarse_pos : 0 < coarse := by norm_num [coarse]

theorem bridges (P : Packing square coarse) (x y : Sphere) :
    ∃ s : Fin 5 → P.points, (∀ t, compatible x.val (s t).val.val ∧
      compatible (s t).val.val y.val) ∧ ∀ t v, t ≠ v → 4*radius^2 ≤ square (s t).val (s v).val := by
  obtain ⟨w,hx,hy⟩ := perpendicular x y
  let r := fun i : Fin 5 => (i.val : ℝ)/100
  have hr (i) : 0 ≤ r i ∧ r i ≤ 1/20 := by
    have h : (i.val:ℝ) ≤ 5 := by exact_mod_cast i.isLt.le
    unfold r
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i.val]
  let u := fun i j => r i*x.val j+Real.sqrt (1-(r i)^2)*w.val j
  have hu (i) : dot (u i) (u i) = 1 := by
    have hx' := x.property
    have hw' := w.property
    have hs : (Real.sqrt (1-(r i)^2))^2 = 1-(r i)^2 :=
      Real.sq_sqrt (by nlinarith [(hr i).1,(hr i).2])
    simp only [u,dot,Fin.sum_univ_three] at hx hw' hx' ⊢
    linear_combination (r i)^2*hx' + (Real.sqrt (1-(r i)^2))^2*hw' +
      2*r i*Real.sqrt (1-(r i)^2)*hx + hs
  have hux (i) : dot x.val (u i) = r i := by
    have hxx := x.property
    simp only [u,dot,Fin.sum_univ_three] at hx hxx ⊢
    linear_combination r i*hxx + Real.sqrt (1-(r i)^2)*hx
  have huy (i) : dot y.val (u i) = r i*dot y.val x.val := by
    simp only [u,dot,Fin.sum_univ_three] at hy ⊢
    linear_combination Real.sqrt (1-(r i)^2)*hy
  choose s hs using fun i => P.covers symm refl coarse_pos ⟨u i,hu i⟩
  have he (z : Sphere) (i) : |dot z.val (s i).val.val-dot z.val (u i)| ≤ 1/1000 := by
    rw [abs_sub_comm]
    exact abs_le_of_sq_le_sq ((projection z ⟨u i,hu i⟩ (s i).val).trans
      ((hs i).le.trans (by norm_num [coarse]))) (by norm_num)
  have hd : -1 ≤ dot y.val x.val := by
    have h := (show 0 ≤ ∑ i, (y.val i + x.val i)^2 from Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have h₁ := x.property
    have h₂ := y.property
    simp only [dot,Fin.sum_univ_three] at h h₁ h₂ ⊢
    linarith
  refine ⟨s,?_,?_⟩
  · intro i
    unfold compatible
    rw [dot_comm _ y.val]
    constructor
    · linarith [(abs_le.mp (he x i)).1,hux i,(hr i).1]
    · linarith [(abs_le.mp (he y i)).1,huy i,mul_le_mul_of_nonneg_left hd (hr i).1,(hr i).2]
  intro i j hij
  have ht (k) : |dot x.val (s k).val.val-r k| ≤ 1/1000 := by rw [← hux k]; exact he x k
  have hl (p q : Fin 5) (h : p < q) : 2*radius ≤ dot x.val (s q).val.val-dot x.val (s p).val.val := by
    have h' : (p.val:ℝ)+1 ≤ q.val := by exact_mod_cast h
    have h₁ := (abs_le.mp (ht p)).2
    have h₂ := (abs_le.mp (ht q)).1
    unfold r at h₁ h₂
    unfold radius
    linarith
  have hsep : 2*radius ≤ |dot x.val (s i).val.val - dot x.val (s j).val.val| := by
    rcases lt_or_gt_of_ne hij with h|h
    · rw [abs_sub_comm]; exact (hl _ _ h).trans (le_abs_self _)
    exact (hl _ _ h).trans (le_abs_self _)
  have hq := pow_le_pow_left₀ (by norm_num [radius]) hsep 2
  rw [sq_abs] at hq
  exact (show 4*radius^2 = (2*radius)^2 by ring).trans_le (hq.trans (projection x _ _))

end
end SingleCopyGisin.Svetlichny.Sphere
