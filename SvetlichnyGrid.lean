module

public import SvetlichnyLayers

@[expose] public section

namespace SingleCopyGisin.Svetlichny
open scoped BigOperators
noncomputable section

variable {X Y A U : Type} [Fintype A] [Fintype U] {M : X → Ensemble A} {r : ℝ}

namespace Sector

structure Grid (S : Sector M Y U r) where
  levels : Finset ℝ
  lo : ℝ → ℝ
  bounds : ∀ b ∈ levels, lo b ≤ b ∧ b ≤ 2*r
  length : ∑ b ∈ levels, (b - lo b) = 4*r
  sum_eq : ∀ x a, S.active x a → ∀ t, t ≤ r →
    (∑ b ∈ levels, if b ≤ S.s x a then step (lo b) b t else 0) = halfSq (S.s x a+t)

theorem has_grid [Fintype X] (S : Sector M Y U r) : Nonempty S.Grid := by
  classical
  let v := (Finset.univ.filter (fun p : X × A => S.active p.1 p.2)).image (fun p => S.s p.1 p.2)
  have hv : ∀ a ∈ v, |a| ≤ 2*r := by
    intro a ha
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
    exact S.s_bound _ _ (Finset.mem_filter.mp hp).2
  obtain ⟨u,lo,_,hu,hL,he⟩ := finite_thresholds r S.radius v hv
  refine ⟨⟨u,lo,hu,hL,?_⟩⟩
  intro x a ha
  exact he _ (Finset.mem_image.mpr ⟨(x,a),Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩,rfl⟩)

namespace Grid

variable {S : Sector M Y U r}

def term (G : Grid S) (b : G.levels) :=
  S.layer (G.lo b) b (G.bounds b b.property).1 (G.bounds b b.property).2

theorem total_length (G : Grid S) : ∑ b : G.levels, (b.val - G.lo b) = 4*r :=
  (Finset.sum_coe_sort G.levels (fun b => b - G.lo b)).trans G.length

theorem base_sum_bound (G : Grid S) (x : X) (i : A) (u : U) :
    ∑ b : G.levels, (G.term b).base x i u ≤
      120 * (M x).p i * r^2 * (S.w u + (∑ v, S.w v) * S.h u) := by
  refine (Finset.sum_le_sum fun (b : G.levels) _ => S.base_bound _ _ (G.bounds b b.property).1
    (G.bounds b b.property).2 x i u).trans_eq ?_
  rw [← Finset.mul_sum,G.total_length]
  ring

theorem right_sum (G : Grid S) (x : X) (i : A) (u : U) (h : S.active x i)
    (t : ℝ) (ht : S.w u ≠ 0 → t ≤ r) :
    (∑ b : G.levels, S.left b x i * (step (G.lo b) b t * S.w u)) =
      (M x).p i * S.w u * halfSq (S.s x i+t) := by
  classical
  by_cases hu : S.w u = 0
  · simp [hu]
  rw [← G.sum_eq x i h t (ht hu),Finset.mul_sum]
  rw [← Finset.sum_coe_sort G.levels]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hb : b.val ≤ S.s x i <;> simp [left,h,hb]; ring

def Clear (S : Sector M Y U r) (x : X) (i : A) (u : U) : Prop :=
  (S.R.prob x i = 0 ∨ (S.w u = 0 ∧ S.h u = 0)) ∧ (S.active x i → S.h u = 0)

theorem term_eq (G : Grid S) (b : G.levels) (x : X) (i : A) (u : U)
    (hs : Clear S x i u) (t : U → ℝ) :
    (G.term b).P.complete S.R (S.left b) (fun (_ : Unit) v =>
      step (G.lo b) b (t v) * S.w v) x () i u =
      S.left b x i * (step (G.lo b) b (t u) * S.w u) := by
  classical
  rcases hs.1 with h|⟨h₁,h₂⟩
  · apply Pad.complete_eq _ _ _ _ _ _ _ _ h
    by_cases hi : S.active x i
    · simp [term,layer,pad,hs.2 hi]
    · simp [left,hi]
  · simp [term,layer,pad,Pad.complete,Pad.extend,Pad.W,h₁,h₂]

theorem near_value (G : Grid S) (x : X) (y : Y) (i : A) (u : U)
    (hs : Clear S x i u) (ha : S.active x i) :
    (∑ b : G.levels, (G.term b).value x y i u) =
      (M x).p i * S.w u * halfSq (S.s x i+S.t y u) := by
  rw [← G.right_sum x i u ha _ (S.t_bound y u)]
  exact Finset.sum_congr rfl fun b _ => G.term_eq b x i u hs (S.t y)

theorem near_base (G : Grid S) (x : X) (i : A) (u : U)
    (hs : Clear S x i u) (ha : S.active x i) :
    (∑ b : G.levels, (G.term b).base x i u) =
      (M x).p i * S.w u * halfSq (S.s x i+S.t₀ u) := by
  rw [← G.right_sum x i u ha _ (S.t₀_bound u)]
  exact Finset.sum_congr rfl fun b _ => G.term_eq b x i u hs S.t₀

theorem zero_value (G : Grid S) (x : X) (y : Y) (i : A) (u : U)
    (hs : Clear S x i u) (ha : ¬ S.active x i ∨ S.w u = 0) (b : G.levels) :
    (G.term b).value x y i u = 0 ∧ (G.term b).base x i u = 0 := by
  constructor
  · refine (G.term_eq b x i u hs (S.t y)).trans ?_
    rcases ha with h|h <;> simp [left,h]
  · refine (G.term_eq b x i u hs S.t₀).trans ?_
    rcases ha with h|h <;> simp [left,h]

end Grid
end Sector

end
end SingleCopyGisin.Svetlichny
