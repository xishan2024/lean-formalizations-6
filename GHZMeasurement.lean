module

public import SingleCopyGisin
public import AlgebraicGHZ
public import GHZFinite

@[expose] public section

open scoped BigOperators
namespace SingleCopyGisin

def ghzRotate (x u : ℝ × ℝ) : ℝ × ℝ :=
  (x.1*u.1-x.2*u.2,x.2*u.1+x.1*u.2)

theorem ghz_rotate_first (x : ℝ × ℝ) : ghzRotate x (1,0) = x := by
  ext <;> simp [ghzRotate]

theorem ghz_rotate_perp (x u : ℝ × ℝ) :
    ghzRotate x (ghzPerp u) = ghzPerp (ghzRotate x u) := by
  ext <;> dsimp [ghzRotate,ghzPerp] <;> ring

theorem ghz_rotate_norm (x u : ℝ × ℝ) (hx : x.1^2+x.2^2=1) :
    (ghzRotate x u).1^2 + (ghzRotate x u).2^2 = u.1^2+u.2^2 := by
  dsimp [ghzRotate]
  linear_combination (u.1^2+u.2^2)*hx

theorem ghz_rotate_det (x u v : ℝ × ℝ) (hx : x.1^2+x.2^2=1) :
    ghzDet (ghzRotate x u) (ghzRotate x v) = ghzDet u v := by
  dsimp [ghzRotate,ghzDet]
  linear_combination (u.1*v.2-u.2*v.1)*hx

def ghzVec (u : ℝ × ℝ) (j : Fin 2) : ℝ := if j = 0 then u.1 else u.2

def ghzCol (u : ℝ × ℝ) (j : Fin 2) : ℝ × ℝ := if j = 0 then u else ghzPerp u

noncomputable def ghzBasis (h : Fin 2 → ℂ)
    (hh : ∀ z, ‖h z‖^2 = 1) (u : ℝ × ℝ) (hu : u.1^2+u.2^2=1) : Basis 2 where
  coef := fun z j => h z * (ghzVec (ghzCol u j) z : ℂ)
  inner := by
    intro a b
    have hh' (z : Fin 2) : star (h z) * h z = 1 := by
      rw [mul_comm,Complex.star_def,Complex.mul_conj,← Complex.sq_norm,hh]
      norm_num
    have id (z : Fin 2) (r s : ℝ) :
        star (h z * (r : ℂ)) * (h z * (s : ℂ)) = (r : ℂ)*(s : ℂ) := by
      rw [star_mul,show star (r : ℂ) = (r : ℂ) by simp [Complex.star_def]]
      calc
        _ = (star (h z)*h z) * ((r:ℂ)*(s:ℂ)) := by ring
        _ = _ := by rw [hh',one_mul]
    simp only [Fin.sum_univ_two,id]
    fin_cases a <;> fin_cases b <;> norm_num [ghzCol,ghzVec,ghzPerp]
    all_goals (norm_cast; nlinarith [hu])

theorem ghz_born_two_words {n : ℕ} (ψ : PureState (fun _ : Fin n => 2))
    (a b : ℂ) (hp : ∀ z, ψ.amp z = GHZ.amp a b z)
    (U : Fin n → Basis 2) (y : Word (fun _ : Fin n => 2)) :
    born ψ U y =
      ‖(∏ i : Fin n, star ((U i).coef 0 (y i))) * a +
        (∏ i : Fin n, star ((U i).coef 1 (y i))) * b‖^2 := by
  unfold born
  simp_rw [hp,GHZ.amp,mul_add,Finset.sum_add_distrib]
  congr 2
  congr 1
  · rw [Finset.sum_eq_single (fun _ => 0)]
    · simp
    · intro z _ h; simp [h]
    · simp
  · rw [Finset.sum_eq_single (fun _ => 1)]
    · simp
    · intro z _ h; simp [h]
    · simp

#print axioms ghzBasis
#print axioms ghz_born_two_words
theorem ghz_born_projected_pair {n : ℕ}
    (ψ : PureState (fun _ : Fin n => 2)) (α β : ℂ)
    (hp : ∀ z, ψ.amp z = GHZ.amp α β z)
    (i j : Fin n) (hij : i ≠ j)
    (U : Fin n → Basis 2) (y : Fin n → Fin 2) (x : Fin 2 → ℝ)
    (hs : ∀ l, l ≠ i → l ≠ j → ∀ z, (U l).coef z (y l) = (x z : ℂ))
    (v : ℝ × ℝ) (hv : ∀ z, (U j).coef z (y j) = (ghzVec v z : ℂ)) :
    born ψ U y =
     ‖ghzPairAmp ((x 0 : ℂ)^(n-2)*α) ((x 1 : ℂ)^(n-2)*β)
        ((U i).coef 0 (y i),(U i).coef 1 (y i)) v‖^2 := by
  classical
  rw [ghz_born_two_words ψ α β hp]
  have h (z : Fin 2) :
      (∏ l : Fin n, star ((U l).coef z (y l))) =
        star ((U i).coef z (y i)) * (ghzVec v z : ℂ) * (x z : ℂ)^(n-2) := by
    let f (l : Fin n) := star ((U l).coef z (y l))
    have hi : i ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
    have hj : j ∈ (Finset.univ : Finset (Fin n)).erase i := by simp [hij.symm]
    have hsum : (∏ l : Fin n, f l) =
        (∏ l ∈ GHZ.outside i j, f l) * f j * f i := by
      rw [GHZ.outside, Finset.prod_erase_mul _ f hj, Finset.prod_erase_mul _ f hi]
    have hout : (∏ l ∈ GHZ.outside i j, f l) = (x z : ℂ)^(n-2) := by
      calc
        _ = ∏ _l ∈ GHZ.outside i j, (x z : ℂ) := by
          apply Finset.prod_congr rfl
          intro l hl
          have hm := Finset.mem_erase.mp hl
          simp [f, hs l (Finset.mem_erase.mp hm.2).1 hm.1,Complex.star_def]
        _ = _ := by simp [GHZ.outside_card i j hij]
    change (∏ l : Fin n, f l) = _
    rw [hsum,hout]
    simp [f,hv,Complex.star_def]
    ring
  rw [h 0,h 1]
  simp only [ghzPairAmp,ghzVec]
  norm_num
  congr 2 <;> ring

#print axioms ghz_born_projected_pair
theorem ghz_real_balanced_ray (m : ℕ) (hm : m ≠ 0) (α β : ℂ)
    (ha : α ≠ 0) (hb : β ≠ 0) :
    ∃ x : ℝ × ℝ, x.1^2+x.2^2=1 ∧
      ‖(x.1 : ℂ)^m*α‖ = ‖(x.2 : ℂ)^m*β‖ ∧
      (x.1 : ℂ)^m*α ≠ 0 ∧ (x.2 : ℂ)^m*β ≠ 0 := by
  obtain ⟨v,hv,he,hp⟩ := GHZ.balanced_ray_exists m hm α β ha hb
  let x : ℝ × ℝ := (‖v 0‖,‖v 1‖)
  have hcast (i : Fin 2) (z : ℂ) :
      ‖((‖v i‖ : ℝ) : ℂ)^m*z‖ = ‖star (v i)^m*z‖ := by
    simp [norm_mul,norm_pow,Complex.norm_real,abs_of_nonneg (norm_nonneg _)]
  refine ⟨x,hv,?_,?_,?_⟩
  · change ‖((‖v 0‖ : ℝ) : ℂ)^m*α‖ = ‖((‖v 1‖ : ℝ) : ℂ)^m*β‖
    rw [hcast,hcast]
    nlinarith [norm_nonneg (star (v 0)^m*α),norm_nonneg (star (v 1)^m*β),
      sq_nonneg (‖star (v 0)^m*α‖-‖star (v 1)^m*β‖)]
  · apply norm_ne_zero_iff.mp
    rw [show x.1 = ‖v 0‖ from rfl,hcast]
    exact fun h => (ne_of_gt hp) (by rw [h]; norm_num)
  · apply norm_ne_zero_iff.mp
    rw [show x.2 = ‖v 1‖ from rfl,hcast]
    exact fun h => (ne_of_gt (he ▸ hp)) (by rw [h]; norm_num)

#print axioms ghz_real_balanced_ray
end SingleCopyGisin

