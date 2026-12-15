module

public import SvetlichnyProjection

@[expose] public section

namespace SingleCopyGisin.Svetlichny
open scoped BigOperators
noncomputable section

namespace Net
variable {d n k : ℕ}

def bin (k : ℕ) (x : ℝ) : Fin (2*k+1) := ⟨min ⌊(x+1)*k⌋₊ (2*k),by omega⟩

theorem interval {x : ℝ} (hx : |x| ≤ 1) :
    ((bin k x).val : ℝ) ≤ (x+1)*k ∧ (x+1)*k < ((bin k x).val : ℝ)+1 := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hx
  have h : (x+1)*k ≤ (↑(2*k : ℕ) : ℝ) := by
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  simp only [bin,min_eq_left (Nat.floor_le_of_le h)]
  exact ⟨Nat.floor_le (mul_nonneg (by linarith) (by positivity)),Nat.lt_floor_add_one _⟩

theorem bin_distance (hk : 0 < k) {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (h : bin k x = bin k y) : |x-y| ≤ 1/(k : ℝ) := by
  have h₁ := interval (k := k) hx
  have h₂ := interval (k := k) hy
  rw [h] at h₁
  rw [le_div_iff₀ (by positivity : (0:ℝ) < k),← abs_of_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k),
    ← abs_mul]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

abbrev Code (d n k : ℕ) := (Fin 3 × Fin n × Fin d × Bool) → Fin (2*k+1)

def code (k : ℕ) (s : TripleSample d n) : Code d n k :=
  fun p => let c := (s p.1 p.2.1).val p.2.2.1
           bin k (if p.2.2.2 then c.re else c.im)

theorem card : Fintype.card (Code d n k) = (2*k+1)^(6*d*n) := by
  simp only [Code,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  congr 1
  ring

theorem norm_le (u : Ray d) (i : Fin d) : ‖u.val i‖ ≤ 1 := by
  have h := (energy_bound u.val i).trans_eq u.property
  nlinarith

theorem entry (hk : 0 < k) {s t : TripleSample d n} (h : code k s = code k t)
    (i : Fin 3) (j : Fin n) (l : Fin d) : ‖(s i j).val l - (t i j).val l‖ ≤ 2/(k : ℝ) := by
  have hr := bin_distance hk ((Complex.abs_re_le_norm _).trans (norm_le (s i j) l))
    ((Complex.abs_re_le_norm _).trans (norm_le (t i j) l)) (congrFun h (i,j,l,true))
  have hi := bin_distance hk ((Complex.abs_im_le_norm _).trans (norm_le (s i j) l))
    ((Complex.abs_im_le_norm _).trans (norm_le (t i j) l)) (congrFun h (i,j,l,false))
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re,Complex.sub_im]
  exact (add_le_add hr hi).trans_eq (by ring)

theorem product_pair {a b c e : ℂ} (hc : ‖c‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖a*c-b*e‖ ≤ ‖a-b‖ + ‖c-e‖ := by
  rw [show a*c-b*e = (a-b)*c+b*(c-e) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) hc)
    (mul_le_of_le_one_left (norm_nonneg _) hb)

theorem product_distance (hk : 0 < k) {s t : TripleSample d n} (h : code k s = code k t)
    (x : Fin 3 → Fin n) (z : Word (triple d)) :
    ‖productRay (Distribution.select s x) z - productRay (Distribution.select t x) z‖ ≤
      6/(k : ℝ) := by
  let a := fun i => (s i (x i)).val (z i)
  let b := fun i => (t i (x i)).val (z i)
  have ha (i) : ‖a i‖ ≤ 1 := norm_le _ _
  have hb (i) : ‖b i‖ ≤ 1 := norm_le _ _
  have he (i) : ‖a i-b i‖ ≤ 2/(k : ℝ) := entry hk h _ _ _
  have hb' : ‖b 0*b 1‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hb 1)).trans (hb 0)
  change ‖(∏ i, a i) - ∏ i, b i‖ ≤ _
  rw [Fin.prod_univ_three,Fin.prod_univ_three]
  exact (product_pair (ha 2) hb').trans (by
    have hp := product_pair (a := a 0) (e := b 1) (ha 1) (hb 0)
    exact (add_le_add (hp.trans (add_le_add (he 0) (he 1))) (he 2)).trans_eq (by ring))

theorem energy_distance (hk : 0 < k) {s t : TripleSample d n} (h : code k s = code k t)
    (x : Fin 3 → Fin n) :
    energy (productRay (Distribution.select s x) - productRay (Distribution.select t x)) ≤
      (d : ℝ)^3 * (6/(k : ℝ))^2 := by
  have he := Finset.sum_le_sum (s := Finset.univ)
    (fun z _ => pow_le_pow_left₀ (norm_nonneg _) (product_distance hk h x z) 2)
  simpa [energy,Word,triple,Finset.sum_const] using he

end Net
end
end SingleCopyGisin.Svetlichny
