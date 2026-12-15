module

public import ActualPencilOpen

@[expose] public section

namespace SingleCopyGisin.PairPencil
open scoped Matrix BigOperators Polynomial
open SingleCopyGisin.QubitOpening Filter

theorem sourceBlochChart_positive_cover (x : RealBloch)
    (hl : traceLightCone x) (hp : 0 < x.1) (hd : 0 < x.1 + x.2 2) :
    x = x.1 • sourceBlochChart
      (x.2 0 / (x.1+x.2 2), x.2 1 / (x.1+x.2 2)) := by
  let q := x.1+x.2 2
  have hq : q ≠ 0 := hd.ne'
  have hL : (x.2 0)^2+(x.2 1)^2+(x.2 2)^2=x.1^2 := by
    simpa [traceLightCone,Fin.sum_univ_three,add_assoc] using hl
  have h1 : 1 + (x.2 0/q)^2 + (x.2 1/q)^2 = 2*x.1/q := by
    field_simp [hq]
    dsimp only [q]
    linear_combination hL
  have h2 : 1 - (x.2 0/q)^2 - (x.2 1/q)^2 = 2*x.2 2/q := by
    field_simp [hq]
    dsimp only [q]
    linear_combination -hL
  apply Prod.ext
  · simp [sourceBlochChart]
  · funext i
    fin_cases i
    · change x.2 0 = x.1 * (2*(x.2 0/q)/(1+(x.2 0/q)^2+(x.2 1/q)^2))
      rw [h1]
      field_simp [hq,hp.ne']
    · change x.2 1 = x.1 * (2*(x.2 1/q)/(1+(x.2 0/q)^2+(x.2 1/q)^2))
      rw [h1]
      field_simp [hq,hp.ne']
    · change x.2 2 = x.1 * ((1-(x.2 0/q)^2-(x.2 1/q)^2)/(1+(x.2 0/q)^2+(x.2 1/q)^2))
      rw [h1,h2]
      field_simp [hq,hp.ne']

theorem sourceBlochChart_injective : Function.Injective sourceBlochChart := by
  intro u v h
  have inverse (w : ℝ × ℝ) (i : Fin 2) :
      (sourceBlochChart w).2 i.castSucc /
        ((sourceBlochChart w).1+(sourceBlochChart w).2 2) =
        if i=0 then w.1 else w.2 := by
    have hp : 1+w.1^2+w.2^2 ≠ 0 := by positivity
    let d := 1+w.1^2+w.2^2
    have hd : d ≠ 0 := hp
    have he : 1+(1-w.1^2-w.2^2)/d = 2/d := by
      field_simp [hd]
      dsimp [d]
      ring
    fin_cases i
    · change (2*w.1/d)/(1+(1-w.1^2-w.2^2)/d) = _
      rw [he]
      norm_num
      field_simp [hd]
    · change (2*w.2/d)/(1+(1-w.1^2-w.2^2)/d) = _
      rw [he]
      norm_num
      field_simp [hd]
  apply Prod.ext
  · have hh := inverse u 0
    rw [h,inverse v 0] at hh
    simpa using hh.symm
  · have hh := inverse u 1
    rw [h,inverse v 1] at hh
    simpa using hh.symm

theorem sourceBlochChart_zero_output_unique (L : RealBloch ≃ₗ[ℝ] RealBloch)
    {u v : ℝ × ℝ} (hu : (L (sourceBlochChart u)).2 = 0)
    (hv : (L (sourceBlochChart v)).2 = 0) : u = v := by
  let a := (L (sourceBlochChart u)).1
  let b := (L (sourceBlochChart v)).1
  have ha : a ≠ 0 := by
    intro e
    have H : L (sourceBlochChart u) = 0 := Prod.ext e hu
    have E := L.injective (H.trans (L.map_zero).symm)
    have p := congrArg Prod.fst E
    simp [sourceBlochChart] at p
  have hmix : b • sourceBlochChart u = a • sourceBlochChart v := by
    apply L.injective
    simp only [map_smul]
    apply Prod.ext
    · change b*a=a*b
      exact mul_comm b a
    · simp [hu,hv]
  have hb : b = a := by
    have H := congrArg Prod.fst hmix
    simpa [sourceBlochChart] using H
  apply sourceBlochChart_injective
  rw [hb] at hmix
  exact (smul_right_injective RealBloch ha) hmix

#print axioms sourceBlochChart_positive_cover
#print axioms sourceBlochChart_zero_output_unique
end SingleCopyGisin.PairPencil
