module

public import PrivateFourPartyTransfer
public import SvetlichnyMidpoint

@[expose] public section

namespace SingleCopyGisin.Svetlichny.PrivateFourParty
open scoped BigOperators Matrix
open Sphere
noncomputable section

def anchorMatrix (v : Fin 4 → Sphere) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun j k => liftedBloch (v k).val j

/-- Four affinely independent directions can be placed in every positive
radius sphere cap. This supplies the full-rank mass-and-first-moment
matrix for the manuscript's four small overlap patches. -/
theorem cap_four_anchors (z : Sphere) (ε : ℝ) (hε : 0 < ε) :
    ∃ v : Fin 4 → Sphere, (∀ k, square z (v k) < ε) ∧
      IsUnit (anchorMatrix v).det := by
  obtain ⟨u,hzu,_⟩ := Sphere.perpendicular z z
  obtain ⟨w,hzw,huw⟩ := Sphere.perpendicular z u
  let e : ℝ := min (ε/4) (1/2)
  have he : 0 < e := lt_min (by positivity) (by norm_num)
  have he' : e ≤ 1/2 := min_le_right _ _
  have he'' : e ≤ ε/4 := min_le_left _ _
  let a := 1-e
  let b := Real.sqrt (1-a^2)
  have ha : 0 < a := by dsimp [a]; linarith
  have ha' : a < 1 := by dsimp [a]; linarith
  have hb₀ : 0 < 1-a^2 := by nlinarith
  have hb : 0 < b := Real.sqrt_pos.mpr hb₀
  have hab : a^2+b^2 = 1 := by dsimp [b]; rw [Real.sq_sqrt hb₀.le]; ring
  let x : Vec := fun j => a*z.val j+b*u.val j
  let y : Vec := fun j => a*z.val j-b*u.val j
  let t : Vec := fun j => a*z.val j+b*w.val j
  have hZ := z.property
  have hU := u.property
  have hW := w.property
  have hX : dot x x = 1 := by
    simp only [dot,Fin.sum_univ_three,x] at hZ hU hzu ⊢
    linear_combination a^2*hZ + b^2*hU + 2*a*b*hzu + hab
  have hY : dot y y = 1 := by
    simp only [dot,Fin.sum_univ_three,y] at hZ hU hzu ⊢
    linear_combination a^2*hZ + b^2*hU - 2*a*b*hzu + hab
  have hT : dot t t = 1 := by
    simp only [dot,Fin.sum_univ_three,t] at hZ hW hzw ⊢
    linear_combination a^2*hZ + b^2*hW + 2*a*b*hzw + hab
  let v : Fin 4 → Sphere := ![z,⟨x,hX⟩,⟨y,hY⟩,⟨t,hT⟩]
  refine ⟨v,?_,?_⟩
  · intro k
    fin_cases k
    · simpa [v, Sphere.refl] using hε
    · change square z ⟨x,hX⟩ < ε
      rw [Sphere.inner]
      have hx : dot z.val x = a := by
        simp only [dot,Fin.sum_univ_three,x] at hZ hzu ⊢
        linear_combination a*hZ + b*hzu
      rw [hx]
      dsimp [a]
      linarith
    · change square z ⟨y,hY⟩ < ε
      rw [Sphere.inner]
      have hy : dot z.val y = a := by
        simp only [dot,Fin.sum_univ_three,y] at hZ hzu ⊢
        linear_combination a*hZ - b*hzu
      rw [hy]
      dsimp [a]
      linarith
    · change square z ⟨t,hT⟩ < ε
      rw [Sphere.inner]
      have hh : dot z.val t = a := by
        simp only [dot,Fin.sum_univ_three,t] at hZ hzw ⊢
        linear_combination a*hZ + b*hzw
      rw [hh]
      dsimp [a]
      linarith
  · apply (Matrix.isUnit_iff_isUnit_det _).mp
    apply Matrix.mulVec_injective_iff_isUnit.mp
    let A : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) := Matrix.mulVecLin (anchorMatrix v)
    change Function.Injective A
    apply (injective_iff_map_eq_zero A).mpr
    intro c hc
    have h₀ : c 0 + c 1 + c 2 + c 3 = 0 := by
      have h := congrFun hc 0
      change (anchorMatrix v *ᵥ c) 0 = 0 at h
      simp [anchorMatrix,liftedBloch,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] at h
      linarith
    have hv (j : Fin 3) : z.val j*c 0+x j*c 1+y j*c 2+t j*c 3 = 0 := by
      have h := congrFun hc j.succ
      change (anchorMatrix v *ᵥ c) j.succ = 0 at h
      simp [anchorMatrix,liftedBloch,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,v] at h
      linarith
    have hv' (j : Fin 3) :
        z.val j*(c 0+a*(c 1+c 2+c 3)) + u.val j*(b*(c 1-c 2)) + w.val j*(b*c 3) = 0 := by
      dsimp [x,y,t] at hv
      linear_combination hv j
    have proj (n : Vec) :
        dot n z.val*(c 0+a*(c 1+c 2+c 3)) +
        dot n u.val*(b*(c 1-c 2)) + dot n w.val*(b*c 3) = 0 := by
      simp only [dot,Fin.sum_univ_three]
      linear_combination n 0*hv' 0 + n 1*hv' 1 + n 2*hv' 2
    have h₁ := proj z.val
    have h₂ := proj u.val
    have h₃ := proj w.val
    rw [hZ,hzu,hzw,one_mul,zero_mul,zero_mul,add_zero,add_zero] at h₁
    rw [dot_comm u.val z.val,hzu,hU,huw,zero_mul,one_mul,zero_mul,zero_add,add_zero] at h₂
    rw [dot_comm w.val z.val,dot_comm w.val u.val,hzw,huw,hW,zero_mul,zero_mul,
      one_mul,zero_add,zero_add] at h₃
    have hz₃ : c 3 = 0 := (mul_eq_zero.mp h₃).resolve_left hb.ne'
    have hz₁₂ : c 1 = c 2 := sub_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_left hb.ne')
    have hz₀ : c 0 = 0 := by
      have hh : (1-a)*c 0 = 0 := by linear_combination h₁ - a*h₀
      exact (mul_eq_zero.mp hh).resolve_left (sub_pos.mpr ha').ne'
    have hz₂ : c 2 = 0 := by linarith
    have hz₁ : c 1 = 0 := hz₁₂.trans hz₂
    funext k
    fin_cases k <;> assumption

theorem edge_cap_common_neighborhood {r : ℝ} (hr : 0 < r)
    (x y : Sphere) (h : square x y ≤ 16*r) :
    ∃ v : Fin 4 → Sphere,
      (∀ k, square x (v k) < 40*r ∧ square y (v k) < 40*r) ∧
      IsUnit (anchorMatrix v).det := by
  obtain ⟨v,hv,hunit⟩ := cap_four_anchors x (2*r) (by positivity)
  refine ⟨v,fun k => ⟨by linarith [hv k],?_⟩,hunit⟩
  have ht := Sphere.triangle y x (v k)
  rw [Sphere.symm y x] at ht
  linarith [hv k]

end
end SingleCopyGisin.Svetlichny.PrivateFourParty
