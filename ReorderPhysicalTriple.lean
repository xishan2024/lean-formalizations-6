module

public import PhysicalContinuationSeed

@[expose] public section

namespace SingleCopyGisin

def reorderPhysicalTriple {r n : ℕ} (e : Fin (3+r) ≃ Fin n) (σ : Fin 3 ≃ Fin 3) :
    Fin (3+r) ≃ Fin n :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr σ (Equiv.refl (Fin r))).trans (finSumFinEquiv.trans e))

@[simp] theorem reorderPhysicalTriple_front {r n : ℕ} (e : Fin (3+r) ≃ Fin n)
    (σ : Fin 3 ≃ Fin 3) (j : Fin 3) :
    reorderPhysicalTriple e σ (Fin.castAdd r j) = e (Fin.castAdd r (σ j)) := by
  unfold reorderPhysicalTriple
  have H : finSumFinEquiv.symm (Fin.castAdd r j) = Sum.inl j :=
    (Equiv.symm_apply_eq _).mpr (finSumFinEquiv_apply_left j).symm
  simp only [Equiv.trans_apply,H,Equiv.sumCongr_apply,Sum.map_inl,finSumFinEquiv_apply_left]

@[simp] theorem reorderPhysicalTriple_tail {r n : ℕ} (e : Fin (3+r) ≃ Fin n)
    (σ : Fin 3 ≃ Fin 3) (j : Fin r) :
    reorderPhysicalTriple e σ (Fin.natAdd 3 j) = e (Fin.natAdd 3 j) := by
  unfold reorderPhysicalTriple
  have H : finSumFinEquiv.symm (Fin.natAdd 3 j) = Sum.inr j :=
    (Equiv.symm_apply_eq _).mpr (finSumFinEquiv_apply_right j).symm
  simp only [Equiv.trans_apply,H,Equiv.sumCongr_apply,Sum.map_inr,Equiv.refl_apply,finSumFinEquiv_apply_right]

theorem tripleFiber_swap_front_outputs {r n : ℕ} (e : Fin (3+r) ≃ Fin n)
    (w : Fin r → Fin 2) (k a b : Fin 2) :
    tripleFiber (reorderPhysicalTriple e (Equiv.swap 0 1)) (threeWord k a b) w =
      tripleFiber e (threeWord k b a) w := by
  let e' := reorderPhysicalTriple e (Equiv.swap 0 1)
  funext j
  obtain ⟨i,rfl⟩ := e'.surjective j
  refine Fin.addCases (m := 3) (n := r) ?_ ?_ i
  · intro t
    rw [tripleFiber_front]
    change threeWord k a b t = tripleFiber e (threeWord k b a) w
      (reorderPhysicalTriple e (Equiv.swap 0 1) (Fin.castAdd r t))
    rw [reorderPhysicalTriple_front,tripleFiber_front]
    fin_cases t <;> simp [threeWord,Equiv.swap_apply_def] <;> rfl
  · intro t
    rw [tripleFiber_tail]
    change w t = tripleFiber e (threeWord k b a) w
      (reorderPhysicalTriple e (Equiv.swap 0 1) (Fin.natAdd 3 t))
    rw [reorderPhysicalTriple_tail,tripleFiber_tail]

theorem actualThreePencil_swap_front_outputs {r n : ℕ} (e : Fin (3+r) ≃ Fin n)
    (ψ : QubitState n) (η : Fin r → Fin 2 → ℂ) :
    actualThreePencil (reorderPhysicalTriple e (Equiv.swap 0 1)) ψ η =
      PairPencil.swapOutput (actualThreePencil e ψ η) := by
  funext k a b
  unfold actualThreePencil PairPencil.swapOutput
  apply Finset.sum_congr rfl
  intro w _
  exact congrArg (fun z => (∏ i, η i (w i)) * ψ.amp z) (tripleFiber_swap_front_outputs e w k a b)

theorem oriented_nonD_next_pair {r n : ℕ} (e : Fin (3+r) ≃ Fin n)
    (ψ : QubitState n) (η : Fin r → Fin 2 → ℂ) (flip : Bool)
    (h : Function.Injective (PairPencil.reducedB (orientedThreePencil e ψ flip η))) :
    ¬ PairD ψ (if flip then front1 e else front0 e) (front2 e) := by
  intro hD
  obtain ⟨B,hB⟩ := hD
  cases flip
  · exact pairD_physical_threePencil_not_injective e ψ η
      ⟨B,fun z hz => hB z (Ne.symm hz)⟩ h
  · let e' := reorderPhysicalTriple e (Equiv.swap 0 1)
    have h0 : front0 e' = front1 e := by simp [e',Equiv.swap_apply_def]
    have h2 : front2 e' = front2 e := by simp [e',Equiv.swap_apply_def]
    apply pairD_physical_threePencil_not_injective e' ψ η
    · change PairD ψ (front2 e') (front0 e')
      rw [h0,h2]
      exact ⟨B,fun z hz => hB z (Ne.symm hz)⟩
    · rw [actualThreePencil_swap_front_outputs]
      exact h

end SingleCopyGisin
#print axioms SingleCopyGisin.reorderPhysicalTriple_front
#print axioms SingleCopyGisin.reorderPhysicalTriple_tail

#print axioms SingleCopyGisin.oriented_nonD_next_pair
