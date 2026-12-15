module

public import RankCutDelete

@[expose] public section

namespace SingleCopyGisin
open scoped BigOperators
variable {I : Type} [Fintype I] [DecidableEq I]
variable {X A : I → Type} [∀ i, Fintype (A i)]

/-- The normalized sum of all surviving proper-cut components is an actual
NS₂ model, within the total normalized singleton mass entrywise. -/
theorem close_ns2_of_small_singleton_remainder {k : ℕ}
    (p : Config X → Config A → ℝ)
    (r : Fin k → Config X → Config A → ℝ) (w : Fin k → ℝ) (good : Fin k → Bool)
    (hw : ∀ u, 0 ≤ w u) (hn : ∑ u, w u = 1)
    (hp : ∀ x a, p x a = ∑ u, w u * r u x a)
    (hr : ∀ u x a, r u x a ∈ Set.Icc (0 : ℝ) 1)
    (hgood : ∀ u, good u = true → ∃ c : Cut I, ∃ q : Component X A c, r u = q.prob)
    (δ : ℝ) (hδ : δ < 1) (hbad : (∑ u, if good u then 0 else w u) ≤ δ) :
    ∃ q : Config X → Config A → ℝ, Nonempty (NS2 q) ∧
      ∀ x a, |p x a - q x a| ≤ δ := by
  classical
  let v (u : Fin k) := if good u then w u else 0
  let b (u : Fin k) := if good u then 0 else w u
  let G := ∑ u, v u
  let B := ∑ u, b u
  have hsplit (u : Fin k) : w u = v u + b u := by cases H : good u <;> simp [v,b,H]
  have hGB : G + B = 1 := by
    unfold G B
    rw [← Finset.sum_add_distrib, ← hn]
    apply Finset.sum_congr rfl
    intro u _
    exact (hsplit u).symm
  have hBG : B ≤ δ := hbad
  have hG : 0 < G := by linarith
  have hu : ∃ u, good u = true := by
    by_contra! H
    have z : G = 0 := Finset.sum_eq_zero fun u _ => by simp [v,H u]
    linarith
  obtain ⟨u,hu⟩ := hu
  obtain ⟨c₀,q₀,_⟩ := hgood u hu
  have hselect (u : Fin k) : ∃ c : Cut I, ∃ q : Component X A c,
      good u = true → r u = q.prob := by
    by_cases H : good u = true
    · obtain ⟨c,q,hq⟩ := hgood u H
      exact ⟨c,q,fun _ => hq⟩
    · exact ⟨c₀,q₀,fun h => (H h).elim⟩
  choose c q hq using hselect
  let Q (x : Config X) (a : Config A) := ∑ u, (v u / G) * (q u).prob x a
  have hweighted (u : Fin k) (x : Config X) (a : Config A) :
      v u * (q u).prob x a = v u * r u x a := by
    by_cases H : good u = true
    · rw [hq u H]
    · have Hz : good u = false := Bool.eq_false_iff.mpr H
      simp [v,Hz]
  refine ⟨Q,⟨⟨k,c,fun u => v u/G,
    fun u => div_nonneg (by cases H : good u <;> simp [v,H,hw]) hG.le, ?_,q,fun _ _ => rfl⟩⟩,?_⟩
  · rw [← Finset.sum_div]
    exact div_self hG.ne'
  · intro x a
    have qG : G*Q x a = ∑ u, v u * r u x a := by
      simp only [Q,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      rw [← mul_assoc, ← mul_div_assoc, mul_div_cancel_left₀ _ hG.ne',hweighted]
    have qbounds : Q x a ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · apply nonneg_of_mul_nonneg_right _ hG
        rw [qG]
        exact Finset.sum_nonneg fun u _ => mul_nonneg (by cases H : good u <;> simp [v,H,hw]) (hr u x a).1
      · apply (mul_le_mul_iff_left₀ hG).mp
        rw [mul_comm (Q x a) G, one_mul, qG]
        exact Finset.sum_le_sum fun u _ => mul_le_of_le_one_right (by cases H : good u <;> simp [v,H,hw]) (hr u x a).2
    let z := ∑ u, b u * r u x a
    have hz₀ : 0 ≤ z :=
      Finset.sum_nonneg fun u _ => mul_nonneg (by cases H : good u <;> simp [b,H,hw]) (hr u x a).1
    have hzB : z ≤ B :=
      Finset.sum_le_sum fun u _ => mul_le_of_le_one_right (by cases H : good u <;> simp [b,H,hw]) (hr u x a).2
    have hpGX : p x a = G*Q x a + z := by
      rw [hp,qG]
      simp_rw [hsplit,add_mul,Finset.sum_add_distrib]
      rfl
    have hB₀ : 0 ≤ B := hz₀.trans hzB
    rw [abs_le,hpGX,show G = 1-B by linarith]
    constructor <;> nlinarith [mul_nonneg hB₀ qbounds.1,mul_le_of_le_one_right hB₀ qbounds.2]

end SingleCopyGisin
#print axioms SingleCopyGisin.close_ns2_of_small_singleton_remainder
