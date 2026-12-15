module

public import SvetlichnyTiling

@[expose] public section

namespace SingleCopyGisin.Svetlichny
open scoped BigOperators Topology
open Filter
noncomputable section

variable {R : Type} [Fintype R] {E : R → R → Prop} {w q : R → ℝ}

structure Redistribution (E : R → R → Prop) (w q : R → ℝ) where
  flow : R → R → ℝ
  nonneg : ∀ i j, 0 ≤ flow i j
  row : ∀ i, ∑ j, flow i j = w i
  col : ∀ j, ∑ i, flow i j = q j
  support : ∀ i j, flow i j ≠ 0 → E i j

namespace Redistribution

theorem path [DecidableEq R] (hs : ∀ i j, E i j → E j i) {a b : R}
    (h : Relation.ReflTransGen E a b) :
    ∃ F : R → R → ℝ, (∀ i j, F i j = -F j i) ∧ (∀ i j, ¬E i j → F i j = 0) ∧
      ∀ j, ∑ i, F i j = (if j = b then 1 else 0) - (if j = a then 1 else 0) := by
  induction h with
  | refl => exact ⟨fun _ _ => 0,by simp⟩
  | @tail b c _ hbc ih =>
    obtain ⟨F,hF,hE,hc⟩ := ih
    let G := fun i j => if i = b then (if j = c then (1:ℝ) else 0) else 0
    refine ⟨fun i j => F i j + G i j - G j i,?_,?_,?_⟩
    · intro i j
      dsimp only
      rw [hF i j]
      ring
    · intro i j hn
      dsimp only
      rw [hE i j hn]
      have e (u v : R) (h : ¬ E u v) : G u v = 0 := by
        by_cases hu : u = b
        · subst u
          have hv : v ≠ c := fun e => h (e.symm ▸ hbc)
          simp [G,hv]
        simp [G,hu]
      rw [e i j hn,e j i (fun h => hn (hs _ _ h))]
      ring
    · intro j
      rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,hc]
      have h₁ : ∑ i, G i j = if j = c then 1 else 0 := by simp [G]
      have h₂ : ∑ i, G j i = if j = b then 1 else 0 := by
        by_cases hj : j = b <;> simp [G,hj]
      rw [h₁,h₂]
      ring

theorem nearby (hr : ∀ i, E i i) (hs : ∀ i j, E i j → E j i)
    (a : R) (hc : ∀ i, Relation.ReflTransGen E a i)
    (hw : ∀ i, 0 < w i) (ht : ∑ i, w i = 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q : R → ℝ, (∑ i, q i = 1) → (∀ i, |q i - w i| < ε) →
      (∀ i, 0 < q i) ∧ Nonempty (Redistribution E w q) := by
  classical
  choose F hF hE hcol using fun i => path hs (hc i)
  let g := fun (q : R → ℝ) i j => ∑ k, (q k - w k) * F k i j
  let f := fun q i j => max (g q i j) 0
  let d := fun q i => w i - ∑ j, f q i j
  have hd : ∀ᶠ q in 𝓝 w, ∀ i, 0 < d q i ∧ 0 < q i := by
    rw [eventually_all]
    intro i
    have cont : Continuous (fun q => d q i) := by unfold d f g; fun_prop
    have h : 0 < d w i := by simpa [d,f,g] using hw i
    exact (cont.continuousAt.eventually (lt_mem_nhds h)).and
      ((continuous_apply i).continuousAt.eventually (lt_mem_nhds (hw i)))
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hd
  refine ⟨ε,hε,?_⟩
  intro q htq he
  have hq : ∀ i, 0 < d q i ∧ 0 < q i :=
    hball ((dist_pi_lt_iff hε).mpr (fun i => by rw [Real.dist_eq]; exact he i))
  have hsub (i j) : f q i j - f q j i = g q i j := by
    have hneg : g q j i = -g q i j := by
      unfold g
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro k _
      rw [hF k j i,mul_neg]
    unfold f
    rw [hneg]
    rcases le_total (g q i j) 0 with h|h
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]
    rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
  have hsum (j) : ∑ i, g q i j = q j - w j := by
    unfold g
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,hcol,mul_sub,Finset.sum_sub_distrib]
    by_cases hj : j = a <;> simp [hj,Finset.sum_sub_distrib,htq,ht]
  refine ⟨fun i => (hq i).2,⟨⟨fun i j => f q i j + if i = j then d q i else 0,?_,?_,?_,?_⟩⟩⟩
  · intro i j
    exact add_nonneg (le_max_right _ _) (by split; exact (hq i).1.le; exact le_rfl)
  · intro i
    simp [Finset.sum_add_distrib,d]
  · intro j
    have h := hsum j
    simp_rw [← hsub] at h
    rw [Finset.sum_sub_distrib] at h
    simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,d]
    linarith
  · intro i j h
    by_contra hn
    have hij : i ≠ j := by rintro rfl; exact hn (hr i)
    apply h
    simp [hij,f,g,fun k => hE k i j hn]

end Redistribution
end
end SingleCopyGisin.Svetlichny
