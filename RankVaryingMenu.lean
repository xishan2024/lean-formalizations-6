module

public import RankInductiveStep

@[expose] public section

namespace SingleCopyGisin
open scoped BigOperators
variable {n m : ℕ} {d : Fin n → ℕ}

/-- The original menu may grow with desired accuracy. Compare all conditioned
models only on the one fixed smaller-party witness menu. -/
theorem high_rank_original_induct_varying_menus
    (ψ : PureState d) (i : Fin n) (e : Fin m ≃ Apart i) (V : Basis (d i))
    (b : Fin (d i)) (h : 0 < contractionWeight ψ i (fun p => star (V.coef p b)))
    (k : Fin m → ℕ) (W : ∀ j, Fin (k j) → Basis (d (e j).val))
    (aRef : RWord d i) (cRef : Cut (Apart i))
    (hWitness : ¬ Nonempty (NS2
      (fun (x : Config (fun j : Fin m => Fin (k j))) (a : Word (reindexDims e d)) =>
        born (normalizedContraction ψ i e (fun p => star (V.coef p b)) h)
          (fun j => W j (x j)) a)))
    (hsmall : ∀ ε > 0,
      ∃ (X : Fin n → Type) (U : ∀ j, X j → Basis (d j)) (s : X i) (_ : U i s = V)
        (xRef : Config (fun j : Apart i => X j.val))
        (f : ∀ j : Fin m, Fin (k j) → X (e j).val) (_ : ∀ j t, U (e j).val (f j t) = W j t)
        (M : NS2 (fun (x : Config X) (a : Word d) => born ψ (fun j => U j (x j)) a)),
        (∑ j, if (M.cut j).val = {i} ∨ (M.cut j).valᶜ = {i} then
            M.weight j * (∑ a, (M.box j).prob (joinAt i s xRef) (joinAt i b a)) else 0) ≤ ε) :
    False := by
  classical
  let w := contractionWeight ψ i (fun p => star (V.coef p b))
  let φ := normalizedContraction ψ i e (fun p => star (V.coef p b)) h
  let Y := fun j : Fin m => Fin (k j)
  let A := fun j : Fin m => Fin (d (e j).val)
  let T := TableCoord Y A
  let K := {q : T → ℝ | Nonempty (NS2 (fun (y : Config Y) (a : Config A) => q (y,a)))}
  let P : T → ℝ := fun t => born φ (fun j => W j (t.1 j)) t.2
  have hP : P ∈ K := by
    apply FiniteModels.mem_closed_of_arbitrarily_small_remainder K
      (compact_ns2_tables Y A).isClosed P
    intro u
    let δ : ℝ := 1 / ((u : ℝ)+2)
    have hd : 0 < δ := by dsimp [δ]; positivity
    have hd' : δ < 1 := (div_lt_iff₀ (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) u])
    have hb : δ ≤ 1/((u : ℝ)+1) := one_div_le_one_div_of_le (by positivity) (by linarith)
    obtain ⟨X,U,s,hs,xRef,f,hW,M,hM⟩ := hsmall (w*δ) (mul_pos h hd)
    have hnorm : 0 < contractionWeight ψ i (fun p => star ((U i s).coef p b)) := by
      rw [hs]
      exact h
    have bornId (x : Config (fun j : Apart i => X j.val)) (a : RWord d i) :
        born ψ (fun j => U j (joinAt i s x j)) (joinAt i b a) =
         w * born φ (fun j => U (e j).val (x (e j))) (fun j => a (e j)) := by
      rw [joined_born_eq_conditioned ψ i e U s b x a hnorm]
      simp only [hs,w,φ]
    have total (x : Config (fun j : Apart i => X j.val)) :
        ∑ a : RWord d i, born ψ (fun j => U j (joinAt i s x j)) (joinAt i b a) = w := by
      simp_rw [bornId x]
      rw [← Finset.mul_sum]
      change w * (∑ a : RWord d i, born φ (fun j => U (e j).val (x (e j)))
          ((restWordEquiv e d).symm a)) = w
      rw [(restWordEquiv e d).symm.sum_comp,born_sum_eq_one_rank,mul_one]
    obtain ⟨q,⟨model⟩,hDist⟩ := M.condition_close i s b xRef aRef cRef w δ h hd' total hM
    let q' : T → ℝ := fun t => q
        (reindexConfig (fun j : Apart i => X j.val) e (fun j => f j (t.1 j)))
        (reindexConfig (fun j : Apart i => Fin (d j.val)) e t.2)
    refine ⟨q',⟨(model.reindexParties e).pullbackMenu f⟩,fun t => ?_⟩
    have H := hDist (reindexConfig (fun j : Apart i => X j.val) e (fun j => f j (t.1 j)))
        (reindexConfig (fun j : Apart i => Fin (d j.val)) e t.2)
    rw [bornId] at H
    simp only [reindexConfig,Equiv.piCongrLeft_apply_apply,hW] at H
    rw [mul_div_cancel_left₀ _ h.ne'] at H
    change |q' t - P t| ≤ _
    rw [abs_sub_comm]
    exact H.trans hb
  exact hWitness hP

end SingleCopyGisin
#print axioms SingleCopyGisin.high_rank_original_induct_varying_menus
