module

public import SvetlichnyTransport

@[expose] public section

namespace SingleCopyGisin.Svetlichny
open scoped BigOperators
noncomputable section

variable {X Y A U I L : Type} [Fintype A] [Fintype I] [Fintype U] [Fintype L] [DecidableEq I]

structure Cells (U I : Type) [Fintype U] where
  cell : U → I
  e : I → U → ℝ
  total : ∀ i, ∑ u, e i u = 1
  support : ∀ i u, cell u ≠ i → e i u = 0
  nonneg : ∀ i u, 0 ≤ e i u

namespace Cells

def mass (C : Cells U I) (i : I) (h : U → ℝ) := ∑ u, if C.cell u = i then h u else 0

def withinCell (C : Cells U I) (i : I) (h : U → ℝ) (u : U) :=
  (if C.cell u = i then h u else 0) - C.e i u * C.mass i h

def betweenCells (C : Cells U I) (i j : I) (u : U) := C.e i u - C.e j u

theorem mass_total (C : Cells U I) (h : U → ℝ) : ∑ i, C.mass i h = ∑ u, h u := by
  unfold mass
  rw [Finset.sum_comm]
  simp

omit [Fintype I] in
theorem within_total (C : Cells U I) (i : I) (h : U → ℝ) :
    ∑ u, C.withinCell i h u = 0 := by
  simp only [withinCell,Finset.sum_sub_distrib,← Finset.sum_mul,C.total,one_mul]
  exact sub_self _

omit [Fintype I] in
theorem within_support (C : Cells U I) (i : I) (h : U → ℝ) (u : U)
    (hu : C.cell u ≠ i) : C.withinCell i h u = 0 := by
  simp [withinCell,hu,C.support i u hu]

omit [DecidableEq I] [Fintype I] in
theorem between_total (C : Cells U I) (i j : I) :
    ∑ u, C.betweenCells i j u = 0 := by
  simp only [betweenCells,Finset.sum_sub_distrib,C.total,sub_self]

omit [DecidableEq I] [Fintype I] in
theorem between_support (C : Cells U I) (i j : I) (u : U)
    (hi : C.cell u ≠ i) (hj : C.cell u ≠ j) : C.betweenCells i j u = 0 := by
  simp [betweenCells,C.support i u hi,C.support j u hj]

theorem transfer (C : Cells U I) (h : U → ℝ) (hh : ∑ u, h u = 0) (j : I) (k : I → I)
    (u : U) : h u = ∑ i, (C.withinCell i h u + C.mass i h * C.betweenCells i (k i) u +
      C.mass i h * C.betweenCells (k i) j u) := by
  calc
    _ = ∑ i, ((if C.cell u = i then h u else 0) - C.mass i h * C.e j u) := by
      simp [Finset.sum_sub_distrib,← Finset.sum_mul,C.mass_total,hh]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      unfold withinCell betweenCells
      ring

omit [Fintype I] in
theorem mass_products (C : Cells U I) (h : U → ℝ) (f : L → ℝ) (g : L → U → ℝ)
    (i : I) (he : ∀ u, C.cell u = i → h u = ∑ l, f l * g l u) :
    C.mass i h = ∑ l, f l * C.mass i (g l) := by
  simp only [mass,Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := L))]
  apply Finset.sum_congr rfl
  intro u _
  by_cases hu : C.cell u = i <;> simp [hu,he u]

omit [Fintype I] in
theorem within_products (C : Cells U I) (h : U → ℝ) (f : L → ℝ) (g : L → U → ℝ)
    (i : I) (he : ∀ u, C.cell u = i → h u = ∑ l, f l * g l u) (u : U) :
    C.withinCell i h u = ∑ l, f l * C.withinCell i (g l) u := by
  unfold withinCell
  rw [C.mass_products h f g i he,Finset.mul_sum]
  simp only [mul_sub,Finset.sum_sub_distrib]
  congr 1
  · by_cases hu : C.cell u = i <;> simp [hu,he u]
  · exact Finset.sum_congr rfl fun _ _ => by ring

end Cells

def mask (bad : A → Prop) (f : A → ℝ) (a : A) : ℝ := by
  classical
  exact if bad a then 0 else f a

def centered (bad : A → Prop) (R f : A → ℝ) (a : A) :=
  mask bad f a - (∑ b, mask bad f b) * R a

theorem centered_mean (bad : A → Prop) (R f : A → ℝ) (hr : ∑ a, R a = 1) :
    ∑ a, centered bad R f a = 0 := by
  simp only [centered,Finset.sum_sub_distrib,← Finset.mul_sum,hr,mul_one,sub_self]

theorem centered_zero (bad : A → Prop) (R f : A → ℝ) (a : A)
    (ha : bad a) (hr : R a = 0) : centered bad R f a = 0 := by
  simp [centered,mask,ha,hr]

theorem centered_products (bad : A → Prop) (R h : A → ℝ) (f : L → A → ℝ) (g : L → ℝ)
    (he : ∀ a, h a = ∑ l, f l a * g l) (hz : ∀ a, bad a → h a = 0)
    (ht : ∑ a, h a = 0) (a : A) :
    h a = ∑ l, centered bad R (f l) a * g l := by
  have hm (b : A) : ∑ l, mask bad (f l) b * g l = h b := by
    by_cases hb : bad b
    · simp [mask,hb,hz b hb]
    · simp [mask,hb,he]
  simp only [centered,sub_mul,Finset.sum_sub_distrib,hm]
  simp_rw [mul_right_comm _ (R a),← Finset.sum_mul]
  have e : (∑ l, (∑ b, mask bad (f l) b) * g l) = 0 := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [hm,ht]
  rw [e,zero_mul,sub_zero]

end
end SingleCopyGisin.Svetlichny
