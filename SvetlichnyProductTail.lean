module

public import SvetlichnyHamming

@[expose] public section

namespace SingleCopyGisin.Svetlichny.Cube
open scoped BigOperators
noncomputable section

variable {A : Type} [Fintype A] [DecidableEq A] {n : ℕ}
variable (P : Distribution A) {K δ t : ℝ}

omit [Fintype A] in
theorem symmetry (x y : Fin n → A) : distance x y = distance y x := by
  simp only [distance,eq_comm]

theorem to_set (E : (Fin n → A) → Prop) (h : ∃ x, E x) :
    ∃ f : (Fin n → A) → ℝ, (∀ x y, |f x - f y| ≤ distance x y) ∧
      (∀ x, E x → f x = 0) ∧ ∀ x, ∃ y, E y ∧ f x = distance x y := by
  classical
  let s := Finset.univ.filter E
  have hs : s.Nonempty := by
    obtain ⟨x,hx⟩ := h
    exact ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩⟩
  choose y hy hm using fun x => Finset.exists_min_image s (distance x) hs
  refine ⟨fun x => distance x (y x),?_,?_,fun x => ⟨_,(Finset.mem_filter.mp (hy x)).2,rfl⟩⟩
  · intro x z
    have h₁ := (hm x (y z) (hy z)).trans (triangle x z _)
    have h₂ := (hm z (y x) (hy x)).trans (triangle z x _)
    rw [symmetry z x] at h₂
    rw [abs_le]
    constructor <;> linarith
  · intro x hx
    exact le_antisymm ((hm x x (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩)).trans_eq (self x))
      (nonneg _ _)

theorem one_side (g : (Fin n → A) → ℝ) (hK : 0 < K) (hδ : 0 < δ)
    (hg : ∀ x y, n * (g x - g y)^2 ≤ K * distance x y)
    (ht : 0 < t) (ht' : t ≤ 1) (hle : 2*t*K ≤ δ^2) :
    (P.sample n).prob (fun x => (P.sample n).mean g + δ < g x) ≤ Real.exp (-(t^2*n)) := by
  classical
  let Q := P.sample n
  let E := fun x => Q.mean g + δ < g x
  change Q.prob E ≤ _
  by_cases h : ∃ x, E x
  · obtain ⟨f,hf,hz,hy⟩ := to_set E h
    let z := fun x => Q.mean g + δ - g x
    have he : Q.mean z = δ := by
      unfold z
      rw [Distribution.mean_sub,Distribution.mean_const]
      ring
    have hb (x) : (n:ℝ) * (max (z x) 0)^2 ≤ K*f x := by
      obtain ⟨y,hey,hxy⟩ := hy x
      have ht : z x < g y - g x := by unfold z; exact sub_lt_sub_right hey _
      rw [hxy]
      rcases le_total (z x) 0 with e|e
      · rw [max_eq_right e,zero_pow (by decide : 2 ≠ 0),mul_zero]
        exact mul_nonneg hK.le (nonneg _ _)
      rw [max_eq_left e, symmetry x y]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ e ht.le 2) (by positivity)).trans (hg y x)
    have hm : δ ≤ Q.mean (fun x => max (z x) 0) := he.symm.trans_le (Q.mono fun _ => le_max_left _ _)
    have hm' := (pow_le_pow_left₀ hδ.le hm 2).trans (Q.mean_sq _)
    have hmean : 2*t*n ≤ Q.mean f := by
      have ha := Q.mono hb
      rw [Distribution.mean_mul,Distribution.mean_mul] at ha
      apply le_of_mul_le_mul_left _ hK
      linarith [mul_le_mul_of_nonneg_left (hle.trans hm') (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    have hp : Q.prob E * Real.exp (2*t^2*n) ≤ Real.exp (n*t^2) := by
      refine le_trans ?_ (mgf P ht.le ht' f hf)
      unfold Distribution.prob Distribution.mean
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro x _
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Q.nonneg x)
      dsimp only
      split
      · rename_i hx
        rw [one_mul,hz x hx,sub_zero,Real.exp_le_exp]
        change _ ≤ t*Q.mean f
        linarith [mul_le_mul_of_nonneg_left hmean ht.le]
      · rw [zero_mul]
        exact (Real.exp_pos _).le
    rw [← mul_le_mul_iff_left₀ (Real.exp_pos (2*t^2*n)),← Real.exp_add]
    exact hp.trans_eq (congrArg Real.exp (by ring))
  · have hn (x) : ¬ E x := fun hx => h ⟨x,hx⟩
    simp only [Distribution.prob,hn,ite_false,Distribution.mean_const]
    exact (Real.exp_pos _).le

theorem tail (g : (Fin n → A) → ℝ) (hK : 0 < K) (hδ : 0 < δ)
    (hg : ∀ x y, n * (g x - g y)^2 ≤ K * distance x y)
    (ht : 0 < t) (ht' : t ≤ 1) (hle : 2*t*K ≤ δ^2) :
    (P.sample n).prob (fun x => δ < |g x - (P.sample n).mean g|) ≤ 2*Real.exp (-(t^2*n)) := by
  classical
  let Q := P.sample n
  let h := fun x => -g x
  have hn : Q.mean h = -Q.mean g := by
    simp [Distribution.mean,h,Finset.sum_neg_distrib]
  have hh (x y) : n*(h x-h y)^2 ≤ K*distance x y := by
    rw [show h x - h y = -(g x-g y) by unfold h; ring,neg_sq]
    exact hg x y
  let E := fun i : Bool => if i then (fun x => Q.mean g + δ < g x) else (fun x => Q.mean h + δ < h x)
  have he : (fun x => δ < |g x - Q.mean g|) = fun x => ∃ i, E i x := by
    funext x
    simp only [Bool.exists_bool,E,Bool.false_eq_true,ite_false,ite_true,hn,h,lt_abs]
    exact propext (by constructor <;> rintro (h|h) <;> first | left; linarith | right; linarith)
  change Q.prob (fun x => δ < |g x - Q.mean g|) ≤ _
  rw [he]
  apply (Q.union_bound E).trans
  rw [Fintype.sum_bool,two_mul]
  exact add_le_add (one_side P g hK hδ hg ht ht' hle) (one_side P h hK hδ hh ht ht' hle)

end
end SingleCopyGisin.Svetlichny.Cube
