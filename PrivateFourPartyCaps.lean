module

public import SvetlichnyWindows
public import PrivateFourPartyAnchors

@[expose] public section

namespace SingleCopyGisin.Svetlichny.PrivateFourParty.BroadCap
open Sphere
open scoped BigOperators
noncomputable section

variable {a : ℝ} (P : Packing square a)

/-- Broad tents leave an open patch on both sides of every edge of
the established connected packing graph. -/
def domain (i : P.points) (v : Vec) := distSq i.val.val v ≤ 112*a

def tent (i : P.points) (v : Vec) := max (40*a - distSq i.val.val v) 0

def norming (v : Vec) := ∑ i, tent P i v

theorem tent_nn (i : P.points) (v) : 0 ≤ tent P i v := le_max_right _ _

theorem den_lower (ha : 0 < a) (x : Sphere) : a ≤ norming P x.val := by
  obtain ⟨i,hi⟩ := P.covers symm refl ha x
  rw [symm] at hi
  have h : a ≤ 40*a - square i.val x := by linarith
  exact (h.trans (le_max_left _ 0)).trans
    (Finset.single_le_sum (fun j _ => tent_nn P j x.val) (Finset.mem_univ i))

theorem den_upper (ha : 0 < a) (x : Sphere) :
    norming P x.val ≤ (Fintype.card P.points : ℝ) * (40*a) := by
  have hb (i : P.points) : tent P i x.val ≤ 40*a :=
    max_le (sub_le_self _ (nonneg i.val x)) (by positivity)
  exact (Finset.sum_le_sum (fun i _ => hb i)).trans_eq (by simp)

def windows (ha : 0 < a) : Tests (domain P) where
  edge := edge P
  refl := fun i => by unfold edge; rw [refl]; positivity
  symm := fun i j h => by unfold edge; rw [symm]; exact h
  root := Classical.choice P.nonempty.to_subtype
  connected := connected P ha _
  f i v := tent P i v / norming P v
  nonneg i v hv := div_nonneg (tent_nn _ _ _) (ha.le.trans (den_lower P ha ⟨v,hv⟩))
  total v hv := by
    rw [← Finset.sum_div]
    exact div_self (ha.trans_le (den_lower P ha ⟨v,hv⟩)).ne'
  support i j v hv he hn := by
    have h : square j.val ⟨v,hv⟩ ≤ 40*a := by
      by_contra! h
      apply hn
      change 40*a < distSq j.val.val v at h
      rw [tent,max_eq_right (sub_nonpos.mpr h.le),zero_div]
    change square i.val ⟨v,hv⟩ ≤ 112*a
    change square i.val j.val ≤ 16*a at he
    linarith [triangle i.val j.val ⟨v,hv⟩]

theorem tent_diff (x y : Sphere) (i : P.points) :
    |tent P i x.val - tent P i y.val| ≤ 2*Real.sqrt (square x y) := by
  have h := abs_le_of_sq_le_sq ((projection i.val x y).trans_eq (Real.sq_sqrt (nonneg x y)).symm)
    (Real.sqrt_nonneg _)
  change |max (40*a-square i.val x) 0 - max (40*a-square i.val y) 0| ≤ _
  rw [Sphere.inner,Sphere.inner]
  have hb := abs_le.mp h
  rcases hb with ⟨h₁,h₂⟩
  rw [abs_le]
  simp only [max_def]
  split_ifs <;> constructor <;> linarith

theorem regular (ha : 0 < a) : ∃ L, (windows P ha).Regular L := by
  let c := (Fintype.card P.points : ℝ)
  let K := (2+2*c)/a
  refine ⟨1+K^2,by linarith [sq_nonneg K],?_⟩
  intro i v w hv hw
  let x : Sphere := ⟨v,hv⟩
  let y : Sphere := ⟨w,hw⟩
  let r := Real.sqrt (square x y)
  let f := (windows P ha).f i
  have h₁ : |tent P i v - tent P i w| ≤ 2*r := tent_diff P x y i
  have h₂ : |norming P v - norming P w| ≤ c*(2*r) := by
    rw [norming,norming,← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (fun j _ => tent_diff P x y j)).trans_eq (by simp [r,c]))
  have hy : |f w| ≤ 1 := by
    rw [abs_of_nonneg ((windows P ha).nonneg i w hw)]
    exact (windows P ha).bound _ _ hw
  have h₃ : |f w*(norming P v - norming P w)| ≤ c*(2*r) := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hy).trans h₂
  have he (z) (hz : dot z z = 1) : f z * norming P z = tent P i z :=
    div_mul_cancel₀ (tent P i z) (ha.trans_le (den_lower P ha ⟨z,hz⟩)).ne'
  have h₄ : |f v-f w| ≤ K*r := by
    unfold K
    rw [div_mul_eq_mul_div,le_div_iff₀ ha]
    apply (mul_le_mul_of_nonneg_left (den_lower P ha x) (abs_nonneg (f v-f w))).trans
    change |f v-f w| * norming P v ≤ _
    rw [← abs_of_pos (ha.trans_le (den_lower P ha x) : 0 < norming P v),← abs_mul]
    have eq : (f v-f w)*norming P v = (tent P i v-tent P i w)-f w*(norming P v-norming P w) := by
      linarith [he v hv,he w hw]
    rw [eq]
    exact (abs_sub _ _).trans ((add_le_add h₁ h₃).trans_eq (by ring))
  have h₅ := pow_le_pow_left₀ (abs_nonneg _) h₄ 2
  rw [sq_abs,mul_pow,show r^2 = distSq v w from Real.sq_sqrt (nonneg x y)] at h₅
  exact h₅.trans (mul_le_mul_of_nonneg_right (by linarith) (nonneg x y))

theorem support_strict (ha : 0 < a) (i : P.points) (v : Sphere) :
    0 < (windows P ha).f i v.val ↔ square i.val v < 40*a := by
  have hh : 0 < norming P v.val := ha.trans_le (den_lower P ha v)
  change 0 < max (40*a - square i.val v) 0 / norming P v.val ↔ _
  rw [lt_div_iff₀ hh,zero_mul,lt_max_iff]
  constructor
  · rintro (h|h) <;> linarith
  · intro h
    exact Or.inl (sub_pos.mpr h)

/-- Every overlap edge has four unit directions in its strict interior,
and their mass/first-moment directions are independent. -/
theorem overlap_anchors (ha : 0 < a) (i j : P.points) (h : edge P i j) :
    ∃ v : Fin 4 → Sphere,
      (∀ k, 0 < (windows P ha).f i (v k).val ∧
        0 < (windows P ha).f j (v k).val) ∧ IsUnit (anchorMatrix v).det := by
  obtain ⟨v,hv,hunit⟩ := edge_cap_common_neighborhood ha i.val j.val h
  refine ⟨v,fun k => ⟨(support_strict P ha i (v k)).2 (hv k).1,
    (support_strict P ha j (v k)).2 (hv k).2⟩,hunit⟩

end
end SingleCopyGisin.Svetlichny.PrivateFourParty.BroadCap
