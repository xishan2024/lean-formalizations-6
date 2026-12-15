module

public import RankInductiveLimit
public import RankBornTotal
public import LocalMenus

@[expose] public section

namespace SingleCopyGisin
open scoped BigOperators
variable {n m : ℕ} {d : Fin n → ℕ}

theorem joined_born_eq_conditioned (ψ : PureState d) (i : Fin n) (e : Fin m ≃ Apart i)
    {X : Fin n → Type} (U : ∀ j, X j → Basis (d j)) (s : X i) (b : Fin (d i))
    (x : Config (fun j : Apart i => X j.val)) (a : RWord d i)
    (h : 0 < contractionWeight ψ i (fun k => star ((U i s).coef k b))) :
    born ψ (fun j => U j (joinAt i s x j)) (joinAt i b a) =
      contractionWeight ψ i (fun k => star ((U i s).coef k b)) *
        born (normalizedContraction ψ i e (fun k => star ((U i s).coef k b)) h)
          (fun j => U (e j).val (x (e j))) (fun j => a (e j)) := by
  let V (j : Fin n) := U j (joinAt i s x j)
  let A := joinAt (D := fun j => Fin (d j)) i b a
  have hu : (fun k => star ((V i).coef k (A i))) = (fun k => star ((U i s).coef k b)) := by
    funext k
    simp only [V,A,joinAt_self]
  obtain H := born_eq_weight_mul_normalizedContraction ψ i e V A (hu ▸ h)
  have hrest (j : Fin m) : V (e j).val = U (e j).val (x (e j)) := by
    simp [V,joinAt_other i s x (e j)]
  have hA (j : Fin m) : A (e j).val = a (e j) := joinAt_other (D := fun j => Fin (d j)) i b a (e j)
  simp_rw [hrest,hA,hu] at H
  exact H

/-- For the very same original-state experiment, suppressing the selected
singleton cut for every accuracy contradicts a lower-party finite witness.
All other steps here are exact probability identities, cut preservation, and
closedness: no filtered measurements appear in the statement. -/
theorem high_rank_original_induct_from_suppression
    (ψ : PureState d) (i : Fin n) (e : Fin m ≃ Apart i)
    (X : Fin n → Type) [∀ j : Apart i, Fintype (X j.val)]
    (U : ∀ j, X j → Basis (d j)) (s : X i) (b : Fin (d i))
    (xRef : Config (fun j : Apart i => X j.val)) (aRef : RWord d i)
    (cRef : Cut (Apart i))
    (h : 0 < contractionWeight ψ i (fun k => star ((U i s).coef k b)))
    (k : Fin m → ℕ) (W : ∀ j, Fin (k j) → Basis (d (e j).val))
    (f : ∀ j : Fin m, Fin (k j) → X (e j).val)
    (hW : ∀ j t, U (e j).val (f j t) = W j t)
    (hWitness : ¬ Nonempty (NS2 (fun (x : Config (fun j : Fin m => Fin (k j))) (a : Word (reindexDims e d)) =>
        born (normalizedContraction ψ i e (fun p => star ((U i s).coef p b)) h) (fun j => W j (x j)) a)))
    (hsmall : ∀ ε > 0,
      ∃ M : NS2 (fun (x : Config X) (a : Word d) => born ψ (fun j => U j (x j)) a),
        (∑ j, if (M.cut j).val = {i} ∨ (M.cut j).valᶜ = {i} then
          M.weight j * (∑ a, (M.box j).prob (joinAt i s xRef) (joinAt i b a)) else 0) ≤ ε) :
    False := by
  classical
  let w := contractionWeight ψ i (fun p => star ((U i s).coef p b))
  let φ := normalizedContraction ψ i e (fun p => star ((U i s).coef p b)) h
  have ht (x : Config (fun j : Apart i => X j.val)) :
      ∑ a : RWord d i, born ψ (fun j => U j (joinAt i s x j)) (joinAt i b a) = w := by
    simp_rw [joined_born_eq_conditioned ψ i e U s b x _ h]
    rw [← Finset.mul_sum]
    change w * (∑ a : RWord d i, born φ (fun j => U (e j).val (x (e j)))
        ((restWordEquiv e d).symm a)) = w
    rw [(restWordEquiv e d).symm.sum_comp,born_sum_eq_one_rank,mul_one]
  obtain ⟨M⟩ := condition_ns2_of_arbitrarily_small_singleton (P :=
      fun (x : Config X) (a : Word d) => born ψ (fun j => U j (x j)) a)
    i s b xRef aRef cRef w h ht hsmall
  have hf (x : Config (fun j : Fin m => Fin (k j))) (a : Word (reindexDims e d)) :
      born ψ (fun j => U j (joinAt i s (reindexConfig (fun j : Apart i => X j.val) e
        (fun j => f j (x j))) j))
        (joinAt i b (reindexConfig (fun j : Apart i => Fin (d j.val)) e a)) / w =
      born φ (fun j => W j (x j)) a := by
    rw [joined_born_eq_conditioned ψ i e U s b _ _ h]
    simp only [reindexConfig,Equiv.piCongrLeft_apply_apply,hW]
    change w * born φ (fun j => W j (x j)) a / w = _
    exact mul_div_cancel_left₀ _ h.ne'
  apply hWitness
  refine ⟨?_⟩
  convert (M.reindexParties e).pullbackMenu f using 1
  funext x a
  exact (hf x a).symm

end SingleCopyGisin
#print axioms SingleCopyGisin.high_rank_original_induct_from_suppression
