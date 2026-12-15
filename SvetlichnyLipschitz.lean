module

public import SvetlichnyTests

@[expose] public section

namespace SingleCopyGisin.Svetlichny
open scoped BigOperators
noncomputable section

variable {R B : Type} [Fintype R] [Fintype B] {S : R → Vec → Prop}
variable {n : ℕ} {d : Fin n → ℕ}

def gap (u v : Fin 2 → ℂ) := ∑ j, ‖u j - v j‖^2

theorem raw_dist (M N : Frame (Fin 2) B) (b : B) :
    distSq (raw (M.row b)) (raw (N.row b)) +
      (gap (M.row b) (N.row b) / 2)^2 +
      ((∑ j, star (M.row b j) * N.row b j).im)^2 =
      (mass M b + mass N b)*gap (M.row b) (N.row b) := by
  simp [distSq,Fin.sum_univ_three,raw,mass,gap,Fin.sum_univ_two,Complex.sq_norm,
    Complex.normSq_apply]
  ring

theorem weighted_dist (M N : Frame (Fin 2) B) (b : B) :
    (mass M b - mass N b)^2 + mass M b * mass N b *
      distSq ((transposeBloch M).t b) ((transposeBloch N).t b) ≤
      (mass M b + mass N b) * gap (M.row b) (N.row b) := by
  have h := raw_dist M N b
  have he : (mass M b - mass N b)^2 + mass M b * mass N b *
      distSq ((transposeBloch M).t b) ((transposeBloch N).t b) =
      distSq (raw (M.row b)) (raw (N.row b)) := by
    have hm := direction_unit M b
    have hn := direction_unit N b
    simp only [dot, Fin.sum_univ_three] at hm hn
    simp [distSq,Fin.sum_univ_three,transposeBloch,transposeDir,← mass_direction]
    linear_combination
      (mass M b * mass N b - mass M b ^ 2) * hm +
      (mass M b * mass N b - mass N b ^ 2) * hn
  rw [he,← h]
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans (le_add_of_nonneg_right (sq_nonneg _))

theorem weighted_test {p q a b L D : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) (hL : 1 ≤ L)
    (h : (a-b)^2 ≤ L*D) :
    (p*a-q*b)^2 ≤ 2*L*((p-q)^2 + p*q*D) := by
  have aux (x y u v : ℝ) (hxy : y ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hu' : u ≤ 1)
      (he : (u-v)^2 ≤ L*D) :
      (x*u-y*v)^2 ≤ 2*L*((x-y)^2 + x*y*D) := by
    have h₁ : u^2 ≤ L := by nlinarith
    have h₂ := mul_le_mul_of_nonneg_left h₁ (sq_nonneg (x-y))
    have h₃ := mul_le_mul_of_nonneg_left he (sq_nonneg y)
    have h₄ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hxy hy)
      ((sq_nonneg _).trans he)
    linarith [sq_nonneg ((x-y)*u-y*(u-v))]
  rcases le_total q p with e|e
  · exact aux p q a b e hq ha ha' h
  · rw [sub_sq_comm,sub_sq_comm p q,mul_comm p q]
    exact aux q p b a e hp hb hb' (by rw [sub_sq_comm]; exact h)

namespace Tests

def Regular (F : Tests S) (L : ℝ) : Prop := 1 ≤ L ∧
  ∀ i t v, dot t t = 1 → dot v v = 1 → (F.f i t - F.f i v)^2 ≤ L*distSq t v

variable (F : Tests S) {L : ℝ}

theorem bound (i : R) (v : Vec) (hv : dot v v = 1) : F.f i v ≤ 1 :=
  (Finset.single_le_sum (f := fun j => F.f j v) (fun j _ => F.nonneg j _ hv)
    (Finset.mem_univ i)).trans_eq (F.total v hv)

theorem difference (hr : F.Regular L) (M N : Frame (Fin 2) B) (i : R) :
    (F.average (transposeBloch M) i - F.average (transposeBloch N) i)^2 ≤
      4*L*∑ b, gap (M.row b) (N.row b) := by
  let t := (transposeBloch M).t
  let v := (transposeBloch N).t
  have ht := (transposeBloch M).unit
  have hv := (transposeBloch N).unit
  have hl : 0 ≤ L := zero_le_one.trans hr.1
  unfold average
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ (∑ b, 2*L*(mass M b + mass N b)) * ∑ b, gap (M.row b) (N.row b) := by
      apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
      · exact fun b _ => mul_nonneg (by positivity) (add_nonneg (mass_nonneg M b) (mass_nonneg N b))
      · exact fun b _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      intro b _
      have h := weighted_test (mass_nonneg M b) (mass_nonneg N b)
        (F.nonneg i _ (ht b)) (F.bound i _ (ht b)) (F.nonneg i _ (hv b)) (F.bound i _ (hv b))
        hr.1 (hr.2 i _ _ (ht b) (hv b))
      rw [mul_assoc (2*L)]
      exact h.trans (mul_le_mul_of_nonneg_left (weighted_dist M N b) (by positivity))
    _ = _ := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib,mass_total,mass_total]
      ring

end Tests
end
end SingleCopyGisin.Svetlichny
