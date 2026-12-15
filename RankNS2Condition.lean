module

public import RankRemainder
public import Coarsening

@[expose] public section

namespace SingleCopyGisin
open scoped BigOperators
variable {I : Type} [Fintype I] [DecidableEq I]
variable {X A : I → Type} [∀ i, Fintype (A i)]

theorem Component.total_prob {c : Cut I} (q : Component X A c) (x : Config X) :
    ∑ a, q.prob x a = 1 := by
  classical
  let e := splitOutcome c.val A
  rw [← e.symm.sum_comp,Fintype.sum_prod_type]
  unfold Component.prob
  have H_L (u : ((j : c.val) → A j) × ((j : (c.valᶜ : Finset I)) → A j)) :
      restrict c.val (e.symm u) = u.1 := congrArg Prod.fst (e.apply_symm_apply u)
  have H_R (u : ((j : c.val) → A j) × ((j : (c.valᶜ : Finset I)) → A j)) :
      restrict c.valᶜ (e.symm u) = u.2 := congrArg Prod.snd (e.apply_symm_apply u)
  simp_rw [H_L,H_R,← Finset.mul_sum,q.right.total,mul_one,q.left.total]

theorem Component.nonneg_prob {c : Cut I} (q : Component X A c) (x : Config X) (a : Config A) :
    0 ≤ q.prob x a := mul_nonneg (q.left.nonneg _ _) (q.right.nonneg _ _)

noncomputable def fixedOutputBox (v : Config A) : Box X A := by
  classical
  exact {
    prob := fun _ a => if a = v then 1 else 0
    nonneg := fun _ a => by split <;> norm_num
    total := fun _ => by simp
    noSignalling := by intro _ _ _ _ _; rfl }

/-- An actual finite NS2 model on the original systems gives an NS2
approximation of the normalized conditional table within the normalized
weight of the selected singleton cut. -/
theorem NS2.condition_close
    {P : Config X → Config A → ℝ} (h : NS2 P) (i : I) (u : X i) (b : A i)
    (xRef : Config (fun j : Apart i => X j.val)) (aRef : Config (fun j : Apart i => A j.val))
    (cRef : Cut (Apart i)) (m δ : ℝ) (hm : 0 < m) (hδ : δ < 1)
    (ht : ∀ x, ∑ a, P (joinAt i u x) (joinAt i b a) = m)
    (hb : (∑ j, if (h.cut j).val = {i} ∨ (h.cut j).valᶜ = {i} then
      h.weight j * (∑ a, (h.box j).prob (joinAt i u xRef) (joinAt i b a)) else 0) ≤ m*δ) :
    ∃ q : Config (fun j : Apart i => X j.val) → Config (fun j : Apart i => A j.val) → ℝ,
       Nonempty (NS2 q) ∧ ∀ x a, |P (joinAt i u x) (joinAt i b a)/m - q x a| ≤ δ := by
  classical
  let p := fun x a => P (joinAt i u x) (joinAt i b a)/m
  let z (j : Fin h.count) (x : Config (fun k : Apart i => X k.val))
      (a : Config (fun k : Apart i => A k.val)) :=
    (h.box j).prob (joinAt i u x) (joinAt i b a)
  let t (j : Fin h.count) := ∑ a, z j xRef a
  let w (j : Fin h.count) := h.weight j * t j / m
  let bad (j : Fin h.count) := (h.cut j).val = {i} ∨ (h.cut j).valᶜ = {i}
  let good (j : Fin h.count) := decide (¬bad j)
  let qRef : Component (fun j : Apart i => X j.val) (fun j : Apart i => A j.val) cRef :=
    ⟨fixedOutputBox (restrict cRef.val aRef),fixedOutputBox (restrict cRef.valᶜ aRef)⟩
  have H (j : Fin h.count) :
      ∃ (r : Config (fun j : Apart i => X j.val) → Config (fun j : Apart i => A j.val) → ℝ),
        (∀ x a, 0 ≤ r x a) ∧ (∀ x, ∑ a, r x a = 1) ∧
        ((¬bad j) → ∃ c' : Cut (Apart i), ∃ q : Component _ _ c', r = q.prob) ∧
        ∀ x a, z j x a = t j * r x a := by
    have scalar (B : Config (fun j : Apart i => X j.val) → Config (fun j : Apart i => A j.val) → ℝ)
        (s : ℝ) (Btot : ∑ a, B xRef a = 1) (heq : ∀ x a, z j x a = s * B x a) : t j = s := by
      change (∑ a, z j xRef a) = s
      simp_rw [heq]
      rw [← Finset.mul_sum,Btot,mul_one]
    rcases conditioned_component_cases (h.cut j) (h.box j) i u b xRef aRef with
      hzero | ⟨c',q,s,_,hEq⟩ | ⟨hOne,s,q,_,hEq⟩
    · have ht₀ : t j = 0 := by simp [t,z,hzero]
      exact ⟨qRef.prob,qRef.nonneg_prob,qRef.total_prob,fun _ => ⟨cRef,qRef,rfl⟩,by simp [z,hzero,ht₀]⟩
    · have hT := scalar q.prob s (q.total_prob xRef) hEq
      exact ⟨q.prob,q.nonneg_prob,q.total_prob,fun _ => ⟨c',q,rfl⟩,by simpa [hT] using hEq⟩
    · have hT := scalar q.prob s (q.total xRef) hEq
      exact ⟨q.prob,q.nonneg,q.total,fun hn => (hn hOne).elim,by simpa [hT] using hEq⟩
  choose r hr₀ hr₁ hrGood hrT using H
  have hw₀ (j : Fin h.count) : 0 ≤ w j :=
    div_nonneg (mul_nonneg (h.weight_nonneg j)
      (Finset.sum_nonneg fun a _ => (h.box j).nonneg_prob _ _)) hm.le
  have hw₁ : ∑ j, w j = 1 := by
    have Hu := ht xRef
    simp_rw [h.decomposes] at Hu
    rw [Finset.sum_comm] at Hu
    simp_rw [← Finset.mul_sum] at Hu
    unfold w
    rw [← Finset.sum_div]
    exact (div_eq_iff hm.ne').mpr (by simpa [t,z] using Hu)
  have hp (x a) : p x a = ∑ j, w j * r j x a := by
    simp only [p,w]
    rw [h.decomposes,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    change h.weight j * z j x a / m = h.weight j * t j / m * r j x a
    rw [hrT]
    ring
  have hr (j x a) : r j x a ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨hr₀ j x a,?_⟩
    rw [← hr₁ j x]
    exact Finset.single_le_sum (fun a _ => hr₀ j x a) (Finset.mem_univ a)
  have hgood (j : Fin h.count) (hj : good j = true) : ∃ c' : Cut (Apart i),
      ∃ q : Component (fun j : Apart i => X j.val) (fun j : Apart i => A j.val) c',
        r j = q.prob := hrGood j (of_decide_eq_true hj)
  have hbad : (∑ j, if good j then 0 else w j) ≤ δ := by
    have hp' : (∑ j, if good j then 0 else w j) =
        (∑ j, if bad j then h.weight j*t j else 0)/m := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      by_cases Hj : bad j <;> simp [good,w,Hj]
    rw [hp']
    exact (div_le_iff₀ hm).mpr (by simpa [bad,t,z,mul_comm] using hb)
  exact close_ns2_of_small_singleton_remainder p r w good hw₀ hw₁ hp hr hgood δ hδ hbad

end SingleCopyGisin
#print axioms SingleCopyGisin.NS2.condition_close
