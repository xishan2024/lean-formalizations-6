module

public import SvetlichnyRandomTail
public import SvetlichnyWindows

@[expose] public section

namespace SingleCopyGisin.Svetlichny.Rotation
open scoped BigOperators
noncomputable section

def point (x : Ray 2) : Sphere := ⟨spin x.val,spin_unit _⟩

theorem spin_formula (x : Ray 2) (i : Fin 3) : spin x.val i = 2*transposeDir (raw x.val) i := by
  have h := spin_raw x.val i
  rw [x.property] at h
  linarith

theorem determinant (x y : Ray 2) :
    Sphere.square (point x) (point y) = 4*‖x.val 0*y.val 1-x.val 1*y.val 0‖^2 := by
  rw [Sphere.inner]
  have h : energy x.val*energy y.val = 1 := by rw [x.property,y.property,one_mul]
  simp [energy,Fin.sum_univ_two,Complex.sq_norm,Complex.normSq_apply] at h
  simp [point,dot,Fin.sum_univ_three,spin_formula,transposeDir,raw,Complex.sq_norm,Complex.normSq_apply]
  linear_combination -2*h

theorem det_act (x y : Pair) (v : Ray 2) :
    act x v.val 0 * act y v.val 1 - act x v.val 1 * act y v.val 0 = x 0*y 1 - x 1*y 0 := by
  have h := congrArg Complex.ofReal v.property
  simp only [energy,Fin.sum_univ_two,Complex.ofReal_add,Complex.sq_norm,
    Complex.normSq_eq_conj_mul_self,Complex.ofReal_one] at h
  simp [act]
  linear_combination (x 0*y 1 - x 1*y 0)*h

theorem isometry (x y v : Ray 2) :
    Sphere.square (point (mul x v)) (point (mul y v)) = Sphere.square (point x) (point y) := by
  rw [determinant,determinant]
  simp only [mul,det_act]

theorem nearby (x y : Ray 2) : Sphere.square (point x) (point y) ≤ 4*D x y := by
  have h := spin_dist x.val y.val
  rw [x.property,y.property] at h
  unfold Sphere.square point D
  dsimp
  linarith

theorem transitive (x y : Ray 2) : ∃ v, mul x v = y := by
  let u : Ray 2 := ⟨![star (x.val 0),-x.val 1],by
    simpa [energy,Fin.sum_univ_two] using x.property⟩
  have h : act x.val u.val = ![1,0] := by
    have hx := congrArg Complex.ofReal x.property
    simp only [energy,Fin.sum_univ_two,Complex.ofReal_add,Complex.sq_norm,
      Complex.normSq_eq_conj_mul_self,Complex.ofReal_one] at hx
    funext j
    fin_cases j <;> simp [act,u]
    all_goals first | linear_combination hx | ring
  refine ⟨mul u y,Subtype.ext ?_⟩
  change act x.val (act u.val y.val) = y.val
  rw [← assoc,h]
  funext j
  fin_cases j <;> simp [act]

theorem surjective (z : Sphere) : ∃ y, point y = z := by
  have hz := z.property
  simp only [dot,Fin.sum_univ_three] at hz
  have hb := (abs_le.mp (Sphere.coord z 2)).1
  by_cases h : z.val 2 = -1
  · have h₁ : z.val 0 = 0 := by nlinarith [sq_nonneg (z.val 1)]
    have h₂ : z.val 1 = 0 := by nlinarith [sq_nonneg (z.val 0)]
    refine ⟨unit 1,Subtype.ext ?_⟩
    funext j
    change spin (unit 1).val j = _
    rw [spin_formula]
    fin_cases j <;> norm_num [transposeDir,raw,unit,h,h₁,h₂]
  let a := Real.sqrt ((1+z.val 2)/2)
  have ha : 0 < a := Real.sqrt_pos.mpr (by linarith [lt_of_le_of_ne hb (Ne.symm h)])
  have ha' : a^2 = (1+z.val 2)/2 := Real.sq_sqrt (by linarith)
  let v : Pair := ![(a : ℂ),⟨z.val 0/(2*a),-z.val 1/(2*a)⟩]
  have he : ‖v 0‖^2 = a^2 := by simp [v]
  have hg : ‖v 1‖^2 = (1-z.val 2)/2 := by
    simp only [v,Matrix.cons_val_one,Matrix.cons_val_zero,Complex.sq_norm,Complex.normSq_apply]
    field_simp
    nlinarith [congrArg (fun b => b*(1-z.val 2)) ha']
  have hp : energy v = 1 := by rw [energy,Fin.sum_univ_two,he,hg,ha']; ring
  refine ⟨⟨v,hp⟩,Subtype.ext ?_⟩
  funext j
  change spin v j = z.val j
  rw [spin_formula (⟨v,hp⟩ : Ray 2)]
  fin_cases j
  · simp [v,transposeDir,raw]
    field_simp
  · simp [v,transposeDir,raw]
    field_simp
  · change 2*((‖v 0‖^2-‖v 1‖^2)/2) = z.val 2
    rw [he,hg,ha']
    ring

end
end SingleCopyGisin.Svetlichny.Rotation
