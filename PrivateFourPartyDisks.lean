module

public import PrivateFourPartyCaps
public import PrivateFourPartySafe

@[expose] public section

namespace SingleCopyGisin.Svetlichny.PrivateFourParty
open scoped BigOperators
open Sphere
noncomputable section

theorem kernel_cap_oscillation (t x y : Sphere) (r : ℝ) (hr : 0 ≤ r)
    (h : square x y ≤ r^2) : |kernel t.val x.val-kernel t.val y.val| ≤ r := by
  have hv := (Sphere.projection t x y).trans h
  have hh := abs_le_of_sq_le_sq hv hr
  unfold kernel
  convert hh using 2
  ring

structure AdjacentDisks (z : Sphere) where
  c₀ : Sphere
  c₁ : Sphere
  near₀ : square z c₀ ≤ 1/34
  near₁ : square z c₁ ≤ 1/34
  separation : 1/9 ≤ square c₀ c₁

/-- Two disks of an absolute, cap-radius-independent size can be placed
near any center. Their centers are separated by a fixed positive distance. -/
theorem adjacent_disks (z : Sphere) : Nonempty (AdjacentDisks z) := by
  obtain ⟨u,hzu,_⟩ := Sphere.perpendicular z z
  let a : ℝ := Real.sqrt (35/36)
  let b : ℝ := 1/6
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have ha₂ : a^2 = 35/36 := Real.sq_sqrt (by norm_num)
  have ha' : 67/68 ≤ a := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h.le) (show 0 ≤ 67/68+a by positivity)]
  let x : Vec := fun j => a*z.val j+b*u.val j
  let y : Vec := fun j => a*z.val j-b*u.val j
  have hz := z.property
  have hu := u.property
  have hX : dot x x = 1 := by
    simp only [dot,Fin.sum_univ_three,x] at hz hu hzu ⊢
    linear_combination a^2*hz + b^2*hu + 2*a*b*hzu + ha₂
  have hY : dot y y = 1 := by
    simp only [dot,Fin.sum_univ_three,y] at hz hu hzu ⊢
    linear_combination a^2*hz + b^2*hu - 2*a*b*hzu + ha₂
  refine ⟨⟨⟨x,hX⟩,⟨y,hY⟩,?_,?_,?_⟩⟩
  · rw [Sphere.inner]
    have hx : dot z.val x = a := by
      simp only [dot,Fin.sum_univ_three,x] at hz hzu ⊢
      linear_combination a*hz + b*hzu
    change 2 - 2*dot z.val x ≤ _
    linarith
  · rw [Sphere.inner]
    have hy : dot z.val y = a := by
      simp only [dot,Fin.sum_univ_three,y] at hz hzu ⊢
      linear_combination a*hz - b*hzu
    change 2 - 2*dot z.val y ≤ _
    linarith
  · change 1/9 ≤ distSq x y
    have h : distSq x y = 4*b^2 := by
      simp only [distSq,Fin.sum_univ_three,dot,x,y] at hu ⊢
      linear_combination 4*b^2*hu
    rw [h]
    norm_num [b]

namespace AdjacentDisks
variable {z : Sphere} (D : AdjacentDisks z)

def center (d : Bool) : Sphere := if d then D.c₁ else D.c₀

def disk (d : Bool) (v : Sphere) : Prop := square (D.center d) v ≤ 1/40000

def chooseFar (t : Vec) : Bool :=
  decide (kernel t (D.c₀).val ≤ kernel t (D.c₁).val)

theorem chooseFar_farther (t : Vec) (d : Bool) (hh : d = D.chooseFar t) :
    kernel t (D.center (!d)).val ≤ kernel t (D.center d).val := by
  subst d
  by_cases hh : kernel t D.c₀.val ≤ kernel t D.c₁.val
  · simpa [chooseFar,center,hh] using hh
  · simp [chooseFar,center,hh,le_of_not_ge hh]

theorem chooseFar_center_bound (t : Sphere) (d : Bool) (hd : d = D.chooseFar t) :
    1/72 ≤ kernel t.val (D.center d).val := by
  have hfar := D.chooseFar_farther t.val d hd
  have hsep : 1/9 ≤ square (D.center d) (D.center (!d)) := by
    cases d
    · simpa [center] using D.separation
    · simpa [center, Sphere.symm D.c₁ D.c₀] using D.separation
  have he := farther_disk_center t.val (D.center d).val (D.center (!d)).val
    t.property (D.center d).property (D.center (!d)).property hfar
  change 1/9 ≤ distSq (D.center d).val (D.center (!d)).val at hsep
  linarith

/-- Alternative disk draws assigned to an outcome keep that outcome's
quantum kernel uniformly positive. -/
theorem chooseFar_disk_bound (t : Sphere) (d : Bool) (hd : d = D.chooseFar t)
    (v : Sphere) (hv : D.disk d v) :
    1/128 ≤ kernel t.val v.val := by
  have he := D.chooseFar_center_bound t d hd
  have hv' : square (D.center d) v ≤ (1/200)^2 := by
    change square (D.center d) v ≤ 1/40000 at hv
    convert hv using 1 <;> norm_num
  have hz := kernel_cap_oscillation t (D.center d) v (1/200) (by norm_num) hv' 
  linarith [(abs_le.mp hz).2]

/-- Outcomes arising from the completion distribution (D) are safe in
either of the two alternative disks, not only in the assigned one. -/
theorem completion_disk_bound (t : Sphere) (d : Bool) (v : Sphere) (hv : D.disk d v)
    (ht : 1/2 ≤ kernel t.val z.val) : 1/4 ≤ kernel t.val v.val := by
  have hcenter : square z (D.center d) ≤ 1/34 := by
    cases d
    · simpa [center] using D.near₀
    · simpa [center] using D.near₁
  have hz : square z v ≤ (1/4)^2 := by
    have he := Sphere.triangle z (D.center d) v
    change square (D.center d) v ≤ 1/40000 at hv
    linarith
  have hd := kernel_cap_oscillation t z v (1/4) (by norm_num) hz
  linarith [(abs_le.mp hd).2]

end AdjacentDisks
end
end SingleCopyGisin.Svetlichny.PrivateFourParty
