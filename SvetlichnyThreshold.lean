module

public import SvetlichnyBloch

@[expose] public section

namespace SingleCopyGisin.Svetlichny
noncomputable section

def halfSq (x : ℝ) := (max x 0)^2 / 2
def step (a b t : ℝ) := halfSq (b+t) - halfSq (a+t)

theorem halfSq_pair (x : ℝ) : halfSq x + halfSq (-x) = x^2 / 2 := by
  rcases le_total x 0 with h|h
  · simp [halfSq,max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
  · simp [halfSq,max_eq_left h,max_eq_right (neg_nonpos.mpr h)]

theorem kernel_signed (t v : Vec) (ht : dot t t = 1) (hv : dot v v = 1) :
    kernel t v = ∑ i, (halfSq (t i + v i) + halfSq (-(t i + v i))) := by
  simp_rw [halfSq_pair,← Finset.sum_div,kernel_eq t v ht hv]

theorem step_nonneg {a b : ℝ} (hab : a ≤ b) (t : ℝ) : 0 ≤ step a b t := by
  unfold step halfSq
  exact sub_nonneg.mpr (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (le_max_right _ _) (max_le_max (by linarith) le_rfl) 2) (by norm_num))

theorem step_bound {a b t r : ℝ} (hab : a ≤ b) (hb : b ≤ 2*r)
    (ht : t ≤ r) (hr : 0 ≤ r) : step a b t ≤ 3*r*(b-a) := by
  let u := max (b+t) 0
  let v := max (a+t) 0
  have hu : u ≤ 3*r := max_le (by linarith) (by linarith)
  have hv : v ≤ u := max_le_max (by linarith) le_rfl
  have hw : u-v ≤ b-a := by unfold u v; grind
  change u^2/2 - v^2/2 ≤ _
  nlinarith [mul_le_mul_of_nonneg_left hw hr, mul_nonneg (sub_nonneg.mpr hv)
    (show 0 ≤ 6*r - (u+v) by linarith)]

theorem step_shift {a b s t : ℝ} (hab : a ≤ b) (hst : s ≤ t) :
    0 ≤ step a b t - step a b s ∧ step a b t - step a b s ≤ (b-a)*(t-s) := by
  unfold step halfSq
  rcases le_total 0 (a+s) with h|h
  · rw [max_eq_left h,max_eq_left (show 0 ≤ a+t by linarith),
      max_eq_left (show 0 ≤ b+t by linarith),max_eq_left (show 0 ≤ b+s by linarith)]
    constructor <;> nlinarith
  rw [max_eq_right h]
  rcases le_total (b+t) 0 with k|k
  · rw [max_eq_right k,max_eq_right (show a+t ≤ 0 by linarith),
      max_eq_right (show b+s ≤ 0 by linarith)]
    constructor <;> nlinarith
  rw [max_eq_left k]
  rcases le_total 0 (b+s) with u|u <;> rcases le_total 0 (a+t) with v|v
  · rw [max_eq_left u,max_eq_left v]
    constructor <;> nlinarith [sq_nonneg (a+s),mul_nonneg u (sub_nonneg.mpr hst),
      mul_nonneg v (neg_nonneg.mpr h)]
  · rw [max_eq_left u,max_eq_right v]
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hst) (neg_nonneg.mpr v)]
  · rw [max_eq_right u,max_eq_left v]
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hab) (neg_nonneg.mpr u)]
  · rw [max_eq_right u,max_eq_right v]
    constructor <;> nlinarith [mul_le_mul (show b+t ≤ b-a by linarith)
      (show b+t ≤ t-s by linarith) k (sub_nonneg.mpr hab)]

theorem step_lipschitz {a b : ℝ} (hab : a ≤ b) (s t : ℝ) :
    |step a b t - step a b s| ≤ (b-a)*|t-s| := by
  rcases le_total s t with h|h
  · rw [abs_of_nonneg (step_shift hab h).1,abs_of_nonneg (sub_nonneg.mpr h)]
    exact (step_shift hab h).2
  · rw [abs_sub_comm,abs_sub_comm t s,abs_of_nonneg (step_shift hab h).1,
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact (step_shift hab h).2

theorem finite_intervals (s : Finset ℝ) (l : ℝ) (hl : ∀ a ∈ s, l ≤ a) :
    ∃ lo : ℝ → ℝ, (∀ a ∈ s, l ≤ lo a ∧ lo a ≤ a) ∧
      ∀ (F : ℝ → ℝ) (t : ℝ), t ∈ s →
        (∑ a ∈ s, if a ≤ t then F a - F (lo a) else 0) = F t - F l := by
  induction s using Finset.induction_on_max with
  | empty => exact ⟨id,by simp⟩
  | insert b s hb ih =>
    have hn : b ∉ s := fun he => (hb b he).false
    obtain ⟨lo,hlo,hF⟩ := ih fun a ha => hl a (Finset.mem_insert_of_mem ha)
    let m := if hs : s.Nonempty then s.max' hs else l
    have hm : l ≤ m ∧ m ≤ b := by
      unfold m
      split
      · rename_i hs
        exact ⟨(hlo _ (s.max'_mem hs)).1.trans (hlo _ (s.max'_mem hs)).2,
          (hb _ (s.max'_mem hs)).le⟩
      · exact ⟨le_rfl,hl b (Finset.mem_insert_self _ _)⟩
    refine ⟨fun a => if a = b then m else lo a,?_,?_⟩
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl|ha
      · simpa using hm
      · dsimp only; rw [ite_eq_right (hb a ha).ne]; exact hlo a ha
    intro F t ht
    simp only [Finset.sum_insert hn]
    have e : (∑ a ∈ s, if a ≤ t then F a - F (if a = b then m else lo a) else 0) =
        ∑ a ∈ s, if a ≤ t then F a - F (lo a) else 0 :=
      Finset.sum_congr rfl fun a ha => by rw [ite_eq_right (hb a ha).ne]
    rw [e]
    rcases Finset.mem_insert.mp ht with rfl|ht
    · rw [ite_eq_left le_rfl]
      by_cases hs : s.Nonempty
      · have hm' : m ∈ s := by simpa [m,hs] using s.max'_mem hs
        have ht' : ∀ a ∈ s, a ≤ m := fun a ha => by
          simpa [m,hs] using s.le_max' a ha
        have H := hF F m hm'
        rw [← sub_add_sub_cancel (F t) (F m) (F l),← H]
        congr 1
        exact Finset.sum_congr rfl fun a ha => by
          rw [ite_eq_left (hb a ha).le,ite_eq_left (ht' a ha)]
      · have he := Finset.not_nonempty_iff_eq_empty.mp hs
        simp [m,he]
    · rw [ite_eq_right (hb t ht).not_ge,zero_add,hF F t ht]

theorem finite_thresholds (r : ℝ) (hr : 0 ≤ r) (s : Finset ℝ)
    (hs : ∀ a ∈ s, |a| ≤ 2*r) :
    ∃ (u : Finset ℝ) (lo : ℝ → ℝ), s ⊆ u ∧
      (∀ a ∈ u, lo a ≤ a ∧ a ≤ 2*r) ∧ (∑ a ∈ u, (a - lo a)) = 4*r ∧
      ∀ x ∈ s, ∀ t : ℝ, t ≤ r →
        (∑ a ∈ u, if a ≤ x then step (lo a) a t else 0) = halfSq (x+t) := by
  let u := insert (2*r) s
  have hu (a : ℝ) (ha : a ∈ u) : -(2*r) ≤ a ∧ a ≤ 2*r := by
    rcases Finset.mem_insert.mp ha with rfl|ha
    · constructor <;> linarith
    · exact abs_le.mp (hs a ha)
  obtain ⟨lo,hl,hF⟩ := finite_intervals u (-(2*r)) fun a ha => (hu a ha).1
  refine ⟨u,lo,Finset.subset_insert _ _,fun a ha => ⟨(hl a ha).2,(hu a ha).2⟩,?_,?_⟩
  · calc
      _ = ∑ a ∈ u, if a ≤ 2*r then a - lo a else 0 :=
        Finset.sum_congr rfl fun a ha => (ite_eq_left (hu a ha).2).symm
      _ = 2*r - -(2*r) := hF id _ (Finset.mem_insert_self _ _)
      _ = _ := by ring
  · intro x hx t ht
    unfold step
    rw [hF (fun z => halfSq (z+t)) x (Finset.mem_insert_of_mem hx)]
    simp [halfSq,max_eq_right (show -(2*r) + t ≤ 0 by linarith)]

end
end SingleCopyGisin.Svetlichny
