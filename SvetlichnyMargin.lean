module

public import SvetlichnyCover

@[expose] public section

namespace SingleCopyGisin.Svetlichny
open scoped BigOperators
noncomputable section

variable {X Y A B U I : Type} [Fintype A] [Fintype B] [Fintype U] [Fintype I]
variable [DecidableEq B] [DecidableEq I] {N : Y → Ensemble B} {T : Transport N U} {y₀ : Y}

namespace Matching
variable {C : Matching T y₀ I} {M : X → Ensemble A} (G : C.Mesh M)

theorem part_sum (C : Matching T y₀ I) (u : U) : ∑ i, C.part i u = T.mass u := by
  simp [part]

theorem part_total (C : Matching T y₀ I) : ∑ i, ∑ u, C.part i u = 1 := by
  rw [Finset.sum_comm]
  simp only [C.part_sum,T.total]

theorem cap_sum (C : Matching T y₀ I) (u : U) :
    ∑ i, ((∑ v, C.part i v) * C.h i u) ≤ 2000000*T.mass u := by
  calc
    _ ≤ ∑ i, ((∑ v, C.part i v) * (2000000*T.mass u)) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (C.cap_bound i u)
        (Finset.sum_nonneg fun v _ => C.part_nonneg i v)
    _ = _ := by rw [← Finset.sum_mul,C.part_total,one_mul]

theorem base_bound (x : X) (a : A) (u : U) :
    ∑ l, (family G l).base x a u ≤
      720*radius^2*(1+2000000)*(M x).p a*T.mass u := by
  have hb (i : I) (e : Sign) :
      ∑ b : (G i e).levels, ((G i e).term b).base x a u ≤
        120*(M x).p a*radius^2*(C.part i u + (∑ v, C.part i v)*C.h i u) :=
    (G i e).base_sum_bound x a u
  simp only [Index,family,Fintype.sum_sigma]
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun e _ => hb i e).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
    Finset.sum_add_distrib,C.part_sum]
  have hcard : (Fintype.card Sign : ℝ) = 6 := by norm_num [Sign]
  rw [hcard]
  have hp := (M x).nonneg a
  linarith [mul_le_mul_of_nonneg_left (C.cap_sum u) (mul_nonneg hp (sq_nonneg radius))]

theorem margin (x : X) (a : A) (u : U) (ha : ¬C.bad M (C.cell u) x a) :
    radius^2/4*(M x).p a*T.mass u ≤ remainder M T.mass (T.v y₀) (family G) x a u := by
  have hp := mul_nonneg ((M x).nonneg a) (T.nonneg u)
  unfold remainder density
  by_cases h : kernel ((M x).t a) (T.v y₀ u) < (3/32)^2/2
  · rw [base_vanish G x a u ha h, sub_zero]
    have he := allowed_near ((M x).unit a) (C.unit (C.cell u))
      (show dot (T.v y₀ u) (T.v y₀ u) = 1 from (N y₀).unit _)
      (le_of_not_gt ha) (C.near y₀ u)
    linarith [mul_le_mul_of_nonneg_left he hp]
  · have hb : radius^2/4 + 720*radius^2*(1+2000000) ≤ (3/32)^2/2 := by norm_num [radius]
    linarith [mul_le_mul_of_nonneg_left (hb.trans (le_of_not_gt h)) hp,base_bound G x a u]

def cost (m : ℝ) := m * (6*(40*radius*displacement*(1+2000000)))

theorem layer_cost : small M T.mass (∑ l, changeTable (family G l))
    (cost (Fintype.card I)) := by
  have hg (i : I) (e : Sign) (y : Y) (u : U) :
      |(C.sector M i e).t y u - (C.sector M i e).t₀ u| ≤ displacement := by
    simp only [sector,sub_sub_sub_cancel_right,project_dist]
    exact C.close y u _
  have h (i : I) (e : Sign) :=
    small_grid (C.sector M i e) (G i e) (C.part_le i) T.total
      (by norm_num : (0:ℝ) ≤ 2000000) (C.cap_bound i) (by unfold displacement; positivity) (hg i e)
  have H := small.sum (fun i => small.sum (h i))
  have hcard : (Fintype.card Sign : ℝ) = 6 := by norm_num [Sign]
  simp only [Index,family,Fintype.sum_sigma]
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hcard,cost] using H

theorem budget (m : ℝ) (hm : 0 ≤ m) (h : m ≤ sizeBound) :
    m*((1+2*m^2)*380*sizeBound)*(3*displacement+cost m) ≤ radius^2/4 := by
  have hb : 0 ≤ sizeBound := by norm_num [sizeBound]
  have hr : 0 ≤ radius := by norm_num [radius]
  have hd : 0 ≤ displacement := by unfold displacement; positivity
  calc
    _ ≤ sizeBound*((1+2*sizeBound^2)*380*sizeBound)*(3*displacement+cost sizeBound) := by
      unfold cost
      gcongr
    _ ≤ _ := by
      have hd' : (2:ℝ)^400 = (2^20)^20 := by rw [← pow_mul]
      unfold cost radius sizeBound displacement
      rw [hd']
      norm_num

theorem locality [Fintype X] (C : Matching T y₀ I) (M : X → Ensemble A)
    (D : Routes M I) (hd : D.bad = C.bad M) (x₀ : X) : Local (law M N) := by
  let G : C.Mesh M := fun i e => Classical.choice (C.sector M i e).has_grid
  refine stable M T x₀ y₀ (family G) C.toPartition D (by unfold displacement; positivity)
    C.close (layer_cost G) ?_ ?_ ?_ (budget _ (by positivity) C.card)
  · rw [hd]
    exact fun x y a u ha => (cover G x y a u ha).1
  · rw [hd]
    exact fun x a u ha => (cover G x y₀ a u ha).2
  · rw [hd]
    exact margin G

end Matching
end
end SingleCopyGisin.Svetlichny
