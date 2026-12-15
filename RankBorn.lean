module

public import RankNormalize

@[expose] public section

namespace SingleCopyGisin
open scoped BigOperators
variable {n m : ℕ} {d : Fin n → ℕ}

theorem product_split_apart {R : Type*} [CommMonoid R] (i : Fin n) (t : Fin n → R) :
    (∏ j, t j) = t i * ∏ j : Apart i, t j.val := by
  classical
  have h₁ := Finset.mul_prod_erase (s := Finset.univ) t (Finset.mem_univ i)
  have h₂ : (∏ j : Apart i, t j.val) = ∏ j ∈ Finset.univ.erase i, t j := by
    exact (Finset.prod_subtype _ (by simp) t).symm
  rw [h₂,h₁]

theorem bornAmplitude_contract (ψ : PureState d) (i : Fin n)
    (U : (j : Fin n) → Basis (d j)) (a : Word d) :
    (∑ z : Word d, (∏ j, star ((U j).coef (z j) (a j))) * ψ.amp z) =
    ∑ b : RWord d i, (∏ j : Apart i, star ((U j.val).coef (b j) (a j.val))) *
      rankContract ψ i (fun k => star ((U i).coef k (a i))) b := by
  classical
  rw [← (Equiv.piSplitAt i (fun j => Fin (d j))).symm.sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  unfold rankContract
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  change (∏ j, star ((U j).coef (joinAt (D := fun j => Fin (d j)) i k b j) (a j))) * ψ.amp (joinAt (D := fun j => Fin (d j)) i k b) = _
  rw [product_split_apart i]
  simp only [joinAt_self,joinAt_other]
  ring

theorem born_eq_weight_mul_normalizedContraction (ψ : PureState d) (i : Fin n)
    (e : Fin m ≃ Apart i) (U : (j : Fin n) → Basis (d j)) (a : Word d)
    (h : 0 < contractionWeight ψ i (fun k => star ((U i).coef k (a i)))) :
    born ψ U a =
      contractionWeight ψ i (fun k => star ((U i).coef k (a i))) *
        born (normalizedContraction ψ i e (fun k => star ((U i).coef k (a i))) h)
          (fun j => U (e j).val) (fun j => a (e j).val) := by
  classical
  let x := fun k => star ((U i).coef k (a i))
  let F := ∑ b : RWord d i, (∏ j : Apart i, star ((U j.val).coef (b j) (a j.val))) *
    rankContract ψ i x b
  have hsum :
    (∑ b : Word (reindexDims e d),
      (∏ j, star ((U (e j).val).coef (b j) (a (e j).val))) *
      (normalizedContraction ψ i e x h).amp b) =
      F / (Real.sqrt (contractionWeight ψ i x) : ℂ) := by
    simp only [normalizedContraction,← mul_div_assoc,← Finset.sum_div]
    congr 1
    unfold F
    rw [← (restWordEquiv e d).sum_comp
      (fun b : RWord d i => (∏ j : Apart i, star ((U j.val).coef (b j) (a j.val))) *
          rankContract ψ i x b)]
    apply Finset.sum_congr rfl
    intro b _
    congr 1
    rw [← e.prod_comp (fun j : Apart i => star ((U j.val).coef ((restWordEquiv e d) b j) (a j.val)))]
    apply Finset.prod_congr rfl
    intro j _
    simp only [restWordEquiv, Equiv.piCongrLeft_apply_apply]
  unfold born
  rw [bornAmplitude_contract ψ i U a]
  change ‖F‖^2 = contractionWeight ψ i x * ‖_‖^2
  rw [hsum]
  simp only [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    div_pow]
  rw [Real.sq_sqrt (show 0 ≤ contractionWeight ψ i x from h.le)]
  field_simp [show contractionWeight ψ i x ≠ 0 from h.ne']

end SingleCopyGisin
#print axioms SingleCopyGisin.born_eq_weight_mul_normalizedContraction
