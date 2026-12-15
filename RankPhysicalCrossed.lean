module

public import RankWordNS

@[expose] public section

namespace SingleCopyGisin
open scoped BigOperators
variable {n m : ℕ} {d : Fin n → ℕ}

noncomputable def physicalRestAmp (ψ : PureState d) (i : Fin n) (e : Fin m ≃ Apart i)
    (V : Basis (d i)) (b : Fin (d i)) :
    LocalWord (dimensionsInOrder (reindexDims e d)) → ℂ :=
  fun z => rankContract ψ i (fun k => star (V.coef k b))
    (restWordEquiv e d ((rankWordEquiv (reindexDims e d)).symm z))

theorem fixedBorn_physical_rest
    (ψ : PureState d) (i : Fin n) (e : Fin m ≃ Apart i)
    (V : Basis (d i)) (b : Fin (d i))
    (U : LocalBasisTuple (dimensionsInOrder (reindexDims e d)))
    (a : LocalWord (dimensionsInOrder (reindexDims e d))) :
    fixedLocalBorn (physicalRestAmp ψ i e V b) U a =
      born ψ (joinAt i V (reindexConfig (fun j : Apart i => Basis (d j.val)) e
        (rankBasisConfig (reindexDims e d) U)))
      (joinAt i b (restWordEquiv e d ((rankWordEquiv (reindexDims e d)).symm a))) := by
  classical
  let D := reindexDims e d
  let W := rankBasisConfig D U
  let h := (rankWordEquiv D).symm a
  let P := joinAt (D := fun j => Basis (d j)) i V (reindexConfig (fun j : Apart i => Basis (d j.val)) e W)
  let c := joinAt (D := fun j => Fin (d j)) i b (restWordEquiv e d h)
  change fixedLocalBorn (physicalRestAmp ψ i e V b) U a = born ψ P c
  have hborn := fixedLocalBorn_of_rankWords D
    (fun z => rankContract ψ i (fun k => star (V.coef k b)) (restWordEquiv e d z))
    W h
  simp only [W,h,basisTuple_config,Equiv.apply_symm_apply] at hborn
  unfold physicalRestAmp
  rw [hborn] 
  unfold born
  rw [bornAmplitude_contract ψ i P c]
  have P0 : P i = V := joinAt_self (D := fun j => Basis (d j)) i V _
  have c0 : c i = b := joinAt_self (D := fun j => Fin (d j)) i b _
  rw [P0,c0]
  congr 2
  rw [← (restWordEquiv e d).sum_comp]
  apply Finset.sum_congr rfl
  intro l _
  congr 1
  rw [← e.prod_comp]
  apply Finset.prod_congr rfl
  intro j _
  change star ((W j).coef (l j) (h j)) =
    star ((P (e j).val).coef (restWordEquiv e d l (e j)) (c (e j).val))
  simp only [P,c,joinAt_other,restWordEquiv,reindexConfig,Equiv.piCongrLeft_apply_apply]

end SingleCopyGisin
#print axioms SingleCopyGisin.fixedBorn_physical_rest
