module

public import RankPhysicalOverlap
public import RankEq7Menu

@[expose] public section

namespace SingleCopyGisin
open scoped BigOperators
variable {n m : ℕ} {d : Fin n → ℕ}

theorem physicalRest_inner (ψ : PureState d) (i : Fin n) (e : Fin m ≃ Apart i)
    (U V : Basis (d i)) (a b : Fin (d i)) :
    tensorInner (physicalRestAmp ψ i e U a) (physicalRestAmp ψ i e V b) =
      contractionInner ψ i (fun z => U.coef z a) (fun z => V.coef z b) := by
  classical
  unfold physicalRestAmp tensorInner contractionInner
  exact ((rankWordEquiv (reindexDims e d)).symm.trans (restWordEquiv e d)).sum_comp
    (fun z : RWord d i => star (rankContract ψ i (fun k => star (U.coef k a)) z) *
       rankContract ψ i (fun k => star (V.coef k b)) z)

theorem physicalRest_mass (ψ : PureState d) (i : Fin n) (e : Fin m ≃ Apart i)
    (U : Basis (d i)) (a : Fin (d i)) :
    (∑ z, ‖physicalRestAmp ψ i e U a z‖^2) =
      contractionWeight ψ i (fun z => star (U.coef z a)) := by
  classical
  unfold physicalRestAmp contractionWeight
  exact ((rankWordEquiv (reindexDims e d)).symm.trans (restWordEquiv e d)).sum_comp
    (fun z : RWord d i => ‖rankContract ψ i (fun k => star (U.coef k a)) z‖^2)

theorem physical_eq13_ratio (ψ : PureState d) (i : Fin n) (e : Fin m ≃ Apart i)
    (p : Fin (d i) → ℝ)
    (hSchmidt : ∀ k l, onePartyGram ψ i k l = if k = l then (p k : ℂ) else 0)
    (U V : Basis (d i)) (a b : Fin (d i))
    (hm : 0 < schmidtMass p (fun z => U.coef z a)) :
    let s := physicalRestAmp ψ i e U a
    let y := physicalRestAmp ψ i e V b
    ‖tensorInner s y / tensorInner s s‖^2 * (∑ z, ‖s z‖^2) =
      overlapRatio p (U,a) (V,b) := by
  dsimp only
  rw [tensorInner_self,physicalRest_inner,physicalRest_mass,
    contractionInner_schmidt ψ i p hSchmidt,
    schmidtMass_actual ψ i p hSchmidt]
  change ‖_ / _‖^2 * schmidtMass p (fun z => U.coef z a) =
      ‖HighRank.ambientDiagInner p (fun z => V.coef z b) (fun z => U.coef z a)‖^2 /
        schmidtMass p (fun z => U.coef z a)
  simp only [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hm,div_pow]
  field_simp [hm.ne'] <;> ring

theorem physical_eq13_nonzero (ψ : PureState d) (i : Fin n) (e : Fin m ≃ Apart i)
    (p : Fin (d i) → ℝ)
    (hSchmidt : ∀ k l, onePartyGram ψ i k l = if k = l then (p k : ℂ) else 0)
    (U : Basis (d i)) (a : Fin (d i))
    (hm : 0 < schmidtMass p (fun z => U.coef z a)) :
    tensorInner (physicalRestAmp ψ i e U a) (physicalRestAmp ψ i e U a) ≠ 0 := by
  rw [tensorInner_self,physicalRest_mass,schmidtMass_actual ψ i p hSchmidt]
  exact Complex.ofReal_ne_zero.mpr hm.ne'

theorem born_slice_zero_of_mass_zero (ψ : PureState d) (i : Fin n)
    (U : Basis (d i)) (b : Fin (d i))
    (V : (j : Apart i) → Basis (d j.val)) (a : RWord d i)
    (h : contractionWeight ψ i (fun z => star (U.coef z b)) = 0) :
    born ψ (joinAt i U V) (joinAt i b a) = 0 := by
  classical
  have hz : rankContract ψ i (fun z => star (U.coef z b)) = 0 := by
    by_contra hn
    exact (contractionWeight_pos ψ i _ hn).ne' h
  unfold born
  rw [bornAmplitude_contract ψ i]
  simp only [joinAt_self]
  rw [hz]
  simp

end SingleCopyGisin
#print axioms SingleCopyGisin.physical_eq13_ratio
#print axioms SingleCopyGisin.born_slice_zero_of_mass_zero
