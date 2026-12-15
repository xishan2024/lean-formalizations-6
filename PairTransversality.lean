module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic

@[expose] public section

namespace SingleCopyGisin.PairPencil
open Filter

def transverseNumerator (a b c d x y : ℝ) : ℝ :=
  d-a+2*b*x+2*c*y-(d+a)*(x^2+y^2)

/-- The possible tangencies of the inverse trace direction have empty
interior in the stereographic Bloch chart. -/
theorem transverse_chart_dense (a b c d : ℝ)
    (h : ¬(a=0 ∧ b=0 ∧ c=0 ∧ d=0)) (x y ε : ℝ) (hε : 0 < ε) :
    ∃ u v : ℝ, |u-x| < ε ∧ |v-y| < ε ∧ transverseNumerator a b c d u v ≠ 0 := by
  by_contra! H
  let t := ε/2
  have ht : 0 < t := by dsimp [t]; linarith
  have htt : t < ε := by dsimp [t]; linarith
  have h1 : |(x+t)-x| < ε := by rw [add_sub_cancel_left,abs_of_pos ht]; exact htt
  have h2 : |(x-t)-x| < ε := by
    rw [show x-t-x = -t by ring,abs_neg,abs_of_pos ht]
    exact htt
  have h3 : |(y+t)-y| < ε := by rw [add_sub_cancel_left,abs_of_pos ht]; exact htt
  have hy : |y-y| < ε := by simp [hε]
  have hx : |x-x| < ε := by simp [hε]
  have h0 := H x y hx hy
  have hp := H (x+t) y h1 hy
  have hm := H (x-t) y h2 hy
  have hq := H x (y+t) hx h3
  have had : (d+a)*t^2 = 0 := by
    unfold transverseNumerator at h0 hp hm
    linear_combination h0-(1/2:ℝ)*(hp+hm)
  have hda : d+a = 0 := (mul_eq_zero.mp had).resolve_right (sq_pos_of_pos ht).ne'
  have hb : b*t = 0 := by
    unfold transverseNumerator at h0 hp
    rw [hda,zero_mul,sub_zero] at h0 hp
    linear_combination (hp-h0)/2
  have hc : c*t = 0 := by
    unfold transverseNumerator at h0 hq
    rw [hda,zero_mul,sub_zero] at h0 hq
    linear_combination (hq-h0)/2
  have hb0 := (mul_eq_zero.mp hb).resolve_right ht.ne'
  have hc0 := (mul_eq_zero.mp hc).resolve_right ht.ne'
  have hDiff : d-a = 0 := by
    simpa [transverseNumerator,hda,hb0,hc0] using h0
  exact h ⟨by linarith, hb0,hc0,by linarith⟩

#print axioms transverse_chart_dense
end SingleCopyGisin.PairPencil

