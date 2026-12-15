module

public import SvetlichnyPacking

@[expose] public section

namespace SingleCopyGisin.Svetlichny
open scoped BigOperators
noncomputable section

abbrev Sphere := {x : Vec // dot x x = 1}

namespace Sphere

def square (x y : Sphere) := distSq x.val y.val

theorem symm (x y : Sphere) : square x y = square y x := by
  unfold square distSq
  exact Finset.sum_congr rfl fun _ _ => sub_sq_comm _ _

theorem refl (x : Sphere) : square x x = 0 := by simp [square,distSq]

theorem nonneg (x y : Sphere) : 0 ≤ square x y := by unfold square distSq; exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem inner (x y : Sphere) : square x y = 2 - 2*dot x.val y.val := by
  have hx := x.property
  have hy := y.property
  simp only [square,distSq,dot,Fin.sum_univ_three] at *
  linarith

theorem triangle (x y z : Sphere) : square x z ≤ 2*square x y + 2*square y z := by
  have h : 0 ≤ ∑ i, (x.val i - 2*y.val i + z.val i)^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  simp only [square,distSq,Fin.sum_univ_three] at *
  linarith

theorem coord (x : Sphere) (i) : |x.val i| ≤ 1 := by
  have h := Finset.single_le_sum (f := fun j => x.val j*x.val j)
    (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
  exact abs_le_of_sq_le_sq (by rw [sq,one_pow]; exact h.trans_eq x.property) zero_le_one

theorem projection (x y z : Sphere) :
    (dot x.val y.val - dot x.val z.val)^2 ≤ square y z := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x.val (fun i => y.val i-z.val i)
  simp only [mul_sub,Finset.sum_sub_distrib] at h
  have hx : ∑ i, (x.val i)^2 = 1 := by simp only [sq]; exact x.property
  rw [hx,one_mul] at h
  exact h

noncomputable def dominant (x : Sphere) :=
  Classical.choose (Finset.exists_max_image Finset.univ (fun i => |x.val i|) Finset.univ_nonempty)

theorem dominates (x : Sphere) (i) : |x.val i| ≤ |x.val (dominant x)| :=
  (Classical.choose_spec (Finset.exists_max_image Finset.univ (fun i => |x.val i|)
    Finset.univ_nonempty)).2 i (Finset.mem_univ _)

abbrev Tag (k : ℕ) := Fin 3 × Bool × (Fin 2 → Fin (2*k+1))

def tag (k : ℕ) (x : Sphere) : Tag k :=
  (dominant x,decide (0 ≤ x.val (dominant x)),fun j => Net.bin k (x.val ((dominant x).succAbove j)))

theorem tag_card (k : ℕ) : Fintype.card (Tag k) = 6*(2*k+1)^2 := by
  simp only [Tag,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  ring

theorem tag_distance {k : ℕ} (hk : 0 < k) {x y : Sphere} (h : tag k x = tag k y) :
    square x y ≤ 6/(k:ℝ)^2 := by
  let i := dominant x
  have hi : dominant y = i := (congrArg Prod.fst h).symm
  have hs : (0 ≤ x.val i ↔ 0 ≤ y.val i) := by
    have he := congrArg (fun p => p.2.1) h
    simpa [tag,hi,i,decide_eq_decide] using he
  have hb (j : Fin 2) : |x.val (i.succAbove j) - y.val (i.succAbove j)| ≤ 1/(k:ℝ) := by
    have he := congrArg (fun p => p.2.2 j) h
    apply Net.bin_distance hk (coord _ _) (coord _ _)
    simpa only [tag,hi,i] using he
  have hadd : |x.val i + y.val i| = |x.val i| + |y.val i| := by
    by_cases hx : 0 ≤ x.val i
    · have hy := hs.mp hx
      simp [abs_of_nonneg hx,abs_of_nonneg hy,abs_of_nonneg (add_nonneg hx hy)]
    have hy := le_of_not_ge (mt hs.mpr hx)
    have hx' := le_of_not_ge hx
    rw [abs_of_nonpos (add_nonpos hx' hy),abs_of_nonpos hx',abs_of_nonpos hy]
    ring
  have he (j : Fin 2) :
      |(x.val (i.succAbove j))^2-(y.val (i.succAbove j))^2| ≤
        (1/(k:ℝ))*|x.val i+y.val i| := by
    rw [sq_sub_sq,abs_mul,mul_comm,hadd]
    apply mul_le_mul (hb j) _ (abs_nonneg _) (by positivity)
    apply (abs_add_le _ _).trans
    exact add_le_add (dominates _ _) (by simpa only [hi] using dominates y (i.succAbove j))
  have h₀ : |x.val i-y.val i| ≤ 2/(k:ℝ) := by
    by_cases hsum : x.val i+y.val i = 0
    · rw [hsum,abs_zero] at hadd
      exact (abs_sub _ _).trans (by rw [← hadd]; positivity)
    apply le_of_mul_le_mul_right _ (abs_pos.mpr hsum)
    rw [mul_comm,← abs_mul,← sq_sub_sq]
    have hx := x.property
    have hy := y.property
    rw [dot,Fin.sum_univ_succAbove _ i,Fin.sum_univ_two] at hx
    rw [dot,Fin.sum_univ_succAbove _ i,Fin.sum_univ_two] at hy
    have h₁ := abs_le.mp (he 0)
    have h₂ := abs_le.mp (he 1)
    simp only [div_eq_mul_inv] at h₁ h₂ ⊢
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [square,distSq,Fin.sum_univ_succAbove _ i,Fin.sum_univ_two]
  have hq := fun j => pow_le_pow_left₀ (abs_nonneg _) (hb j) 2
  have hh := pow_le_pow_left₀ (abs_nonneg _) h₀ 2
  simp only [sq_abs] at hh hq
  exact (add_le_add hh (add_le_add (hq 0) (hq 1))).trans_eq (by ring)

end Sphere
end
end SingleCopyGisin.Svetlichny
