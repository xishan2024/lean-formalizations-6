module

public import PrescribedSchmidt
public import ActualPencilOpen

@[expose] public section

namespace SingleCopyGisin
open scoped BigOperators Matrix
variable {n : ℕ}

theorem replaceSite_comm {D : Fin n → Type} (x : Config D) {i j : Fin n} (h : i ≠ j)
    (u : D i) (v : D j) :
    replaceSite (replaceSite x i u) j v = replaceSite (replaceSite x j v) i u := by
  funext k
  by_cases h₁ : k = i
  · subst k; simp [h]
  · by_cases h₂ : k = j
    · subst k; simp [Ne.symm h]
    · simp [h₁,h₂]

theorem familyAmplitude_expand_site (ψ : QubitState n) (x : Fin n → Basis 2)
    (y : Fin n → Fin 2) (i : Fin n) (U : Basis 2) (b : Fin 2) :
    familyAmplitude ψ.amp (replaceSite x i U) (replaceSite y i b) =
      ∑ t, star (U.coef t b) *
        familyAmplitude ψ.amp (replaceSite x i (computationalBasis 2)) (replaceSite y i t) := by
  classical
  unfold familyAmplitude
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  let prod (V : Basis 2) (a : Fin 2) (j : Fin n) :=
    star ((replaceSite x i V j).coef (z j) (replaceSite y i a j))
  let prodSpectators := ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i,
    star ((x j).coef (z j) (y j))
  have H (V : Basis 2) (a : Fin 2) :
      (∏ j, prod V a j) = prodSpectators * star (V.coef (z i) a) := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    have Ht : prod V a i = star (V.coef (z i) a) := by simp [prod]
    rw [Ht]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    simp [prod,(Finset.mem_erase.mp hj).1]
  change (∏ j, prod U b j) * ψ.amp z =
    ∑ t, star (U.coef t b) * ((∏ j, prod (computationalBasis 2) t j) * ψ.amp z)
  simp_rw [H]
  rw [Finset.sum_eq_single (z i)]
  · simp [computationalBasis,HighRank.unitCoord]; ring
  · intro t _ ht
    simp [computationalBasis,HighRank.unitCoord,Ne.symm ht]
  · simp

namespace PairFrame

def replaceSpectator (F : QubitFrame n) (i : F.Spectators) (U : Basis 2) (b : Fin 2) :
    QubitFrame n :=
  ⟨F.first,F.second,F.distinct,replaceSite F.input i.val U,replaceSite F.outcome i.val b⟩

theorem replaceSpectator_input (F : QubitFrame n) (i : F.Spectators)
    (U : Basis 2) (b : Fin 2) (L R : Basis 2) :
    (F.replaceSpectator i U b).inputAt L R = replaceSite (F.inputAt L R) i.val U := by
  change replaceSite (replaceSite (replaceSite F.input i.val U) F.first L) F.second R =
    replaceSite (replaceSite (replaceSite F.input F.first L) F.second R) i.val U
  rw [replaceSite_comm F.input i.property.1,
    replaceSite_comm (replaceSite F.input F.first L) i.property.2]

theorem replaceSpectator_outcome (F : QubitFrame n) (i : F.Spectators)
    (U : Basis 2) (c a b : Fin 2) :
    (F.replaceSpectator i U c).outcomeAt a b = replaceSite (F.outcomeAt a b) i.val c := by
  change replaceSite (replaceSite (replaceSite F.outcome i.val c) F.first a) F.second b =
    replaceSite (replaceSite (replaceSite F.outcome F.first a) F.second b) i.val c
  rw [replaceSite_comm F.outcome i.property.1,
    replaceSite_comm (replaceSite F.outcome F.first a) i.property.2]

/-- Contract every spectator except i. The retained spectator's coordinate
    is the first argument of the actual triple pencil. -/
noncomputable def triplePencil (F : QubitFrame n) (ψ : QubitState n) (i : F.Spectators) :
    Fin 2 → Fin 2 → Fin 2 → ℂ := fun t a b =>
  (F.replaceSpectator i (computationalBasis 2) t).pairAmplitude ψ
    (computationalBasis 2) (computationalBasis 2) a b

theorem pairAmplitude_eq_pencil (F : QubitFrame n) (ψ : QubitState n) (i : F.Spectators)
    (U : Basis 2) (c a b : Fin 2) :
    (F.replaceSpectator i U c).pairAmplitude ψ
      (computationalBasis 2) (computationalBasis 2) a b =
      PairPencil.pencilContract (F.triplePencil ψ i) (fun t => star (U.coef t c)) a b := by
  let L := computationalBasis 2
  calc
    _ = familyAmplitude ψ.amp (replaceSite (F.inputAt L L) i.val U)
        (replaceSite (F.outcomeAt a b) i.val c) := by
      unfold pairAmplitude familyAmplitude
      rw [F.replaceSpectator_input,F.replaceSpectator_outcome]
    _ = _ := by
      rw [familyAmplitude_expand_site]
      unfold PairPencil.pencilContract
      apply Finset.sum_congr rfl
      intro t _
      rw [mul_comm]
      congr 1
      unfold triplePencil pairAmplitude familyAmplitude
      rw [F.replaceSpectator_input,F.replaceSpectator_outcome]

theorem reducedSecond_eq_physical_pencil (F : QubitFrame n) (ψ : QubitState n) (i : F.Spectators)
    (U : Basis 2) (c : Fin 2) :
    (F.replaceSpectator i U c).reducedSecond ψ =
      PairPencil.reducedContract (F.triplePencil ψ i) (fun t => star (U.coef t c)) := by
  ext a b
  simp only [reducedSecond, F.pairAmplitude_eq_pencil, PairPencil.reducedContract]

/-- Euclidean norm of a two-component projecting bra. -/
noncomputable def braNorm (u : Fin 2 → ℂ) : ℝ := Real.sqrt (‖u 0‖^2 + ‖u 1‖^2)

theorem braNorm_pos (u : Fin 2 → ℂ) (hu : u ≠ 0) : 0 < braNorm u := by
  apply Real.sqrt_pos.mpr
  have h₀ := sq_nonneg ‖u 0‖
  have h₁ := sq_nonneg ‖u 1‖
  by_contra! h
  have h0 : ‖u 0‖ = 0 := by nlinarith
  have h1 : ‖u 1‖ = 0 := by nlinarith
  exact hu (by funext i; fin_cases i; exact norm_eq_zero.mp h0; exact norm_eq_zero.mp h1)

theorem normed_bra_dual_unit (u : Fin 2 → ℂ) (hu : u ≠ 0) :
    ‖star (u 0) / (braNorm u : ℂ)‖^2 + ‖star (u 1) / (braNorm u : ℂ)‖^2 = 1 := by
  have hp := braNorm_pos u hu
  simp only [norm_div,norm_star,div_pow,← add_div,Complex.norm_real,Real.norm_of_nonneg hp.le]
  have h := Real.sq_sqrt (show 0 ≤ ‖u 0‖^2 + ‖u 1‖^2 by positivity)
  change (braNorm u)^2 = _ at h
  rw [← h,div_self (pow_ne_zero 2 hp.ne')]

/-- A physical ordered basis whose outcome 0 is the prescribed nonzero
    projecting bra, normalized. -/
noncomputable def basisOfPhysicalBra (u : Fin 2 → ℂ) (hu : u ≠ 0) : Basis 2 :=
  eq7UnitBasis (fun j => star (u j)/(braNorm u : ℂ)) (normed_bra_dual_unit u hu)

theorem basisOfPhysicalBra_bra (u : Fin 2 → ℂ) (hu : u ≠ 0) (j : Fin 2) :
    star ((basisOfPhysicalBra u hu).coef j 0) = u j / (braNorm u : ℂ) := by
  have H := congrFun (eq7UnitBasis_ray (fun j => star (u j)/(braNorm u : ℂ)) (normed_bra_dual_unit u hu)) j
  change (basisOfPhysicalBra u hu).coef j 0 = star (u j) / (braNorm u : ℂ) at H
  rw [H,star_div₀,star_star]
  congr 1
  exact Complex.conj_ofReal _

theorem reducedContract_scale_div (K : Fin 2 → Fin 2 → Fin 2 → ℂ) (u : Fin 2 → ℂ) (c : ℝ) :
    PairPencil.reducedContract K (fun i => u i / (c : ℂ)) =
      (1 / (c : ℂ)^2) • PairPencil.reducedContract K u := by
  have hP (a b : Fin 2) : PairPencil.pencilContract K (fun i => u i / (c : ℂ)) a b =
      PairPencil.pencilContract K u a b / (c : ℂ) := by
    simp only [PairPencil.pencilContract,← mul_div_assoc,Finset.sum_div]
  ext a b
  simp only [PairPencil.reducedContract]
  change (∑ a', PairPencil.pencilContract K _ a' a *
    star (PairPencil.pencilContract K _ a' b)) =
      (1 / (c : ℂ)^2) * ∑ a', PairPencil.pencilContract K u a' a *
        star (PairPencil.pencilContract K u a' b)
  simp_rw [hP,star_div₀, show star (c : ℂ) = (c : ℂ) from Complex.conj_ofReal _,
    div_mul_div_comm, ← pow_two, ← Finset.sum_div]
  ring

/-- The actual reduced operator after measuring a given projecting bra
    differs from the unnormalized pencil value only by a positive scalar. -/
theorem reducedSecond_eq_normalized_pencil (F : QubitFrame n) (ψ : QubitState n) (i : F.Spectators)
    (u : Fin 2 → ℂ) (hu : u ≠ 0) :
    (F.replaceSpectator i (basisOfPhysicalBra u hu) 0).reducedSecond ψ =
      (1 / (braNorm u : ℂ)^2) • PairPencil.reducedContract (F.triplePencil ψ i) u := by
  rw [F.reducedSecond_eq_physical_pencil]
  simp_rw [basisOfPhysicalBra_bra]
  exact reducedContract_scale_div _ _ _

/-- Same physical ray with selected outcome labeled 1, as needed for
    the smaller Schmidt outcome of the next physical pair. -/
noncomputable def basisOfPhysicalBraOne (u : Fin 2 → ℂ) (hu : u ≠ 0) : Basis 2 :=
  swappedQubitBasis (basisOfPhysicalBra u hu)

@[simp] theorem basisOfPhysicalBraOne_bra (u : Fin 2 → ℂ) (hu : u ≠ 0) (j : Fin 2) :
    star ((basisOfPhysicalBraOne u hu).coef j 1) = u j / (braNorm u : ℂ) := by
  unfold basisOfPhysicalBraOne swappedQubitBasis
  change star ((basisOfPhysicalBra u hu).coef j (Equiv.swap 0 1 1)) = _
  rw [Equiv.swap_apply_right]
  exact basisOfPhysicalBra_bra u hu j

theorem exists_label_one_basis_for_bra (u : Fin 2 → ℂ) (hu : u ≠ 0) :
    ∃ V : Basis 2, ∃ z : ℂ, z ≠ 0 ∧ ∀ j, star (V.coef j 1) = z * u j := by
  have hn : (braNorm u : ℂ) ≠ 0 := by exact_mod_cast (braNorm_pos u hu).ne'
  refine ⟨basisOfPhysicalBraOne u hu,(braNorm u : ℂ)⁻¹,inv_ne_zero hn,fun j => ?_⟩
  rw [basisOfPhysicalBraOne_bra,div_eq_mul_inv,mul_comm]

theorem reducedSecond_eq_normalized_pencil_one (F : QubitFrame n) (ψ : QubitState n) (i : F.Spectators)
    (u : Fin 2 → ℂ) (hu : u ≠ 0) :
    (F.replaceSpectator i (basisOfPhysicalBraOne u hu) 1).reducedSecond ψ =
      (1 / (braNorm u : ℂ)^2) • PairPencil.reducedContract (F.triplePencil ψ i) u := by
  rw [F.reducedSecond_eq_physical_pencil]
  simp_rw [basisOfPhysicalBraOne_bra]
  exact reducedContract_scale_div _ _ _

end PairFrame
end SingleCopyGisin

#print axioms SingleCopyGisin.PairFrame.reducedSecond_eq_physical_pencil

#print axioms SingleCopyGisin.PairFrame.reducedSecond_eq_normalized_pencil

#print axioms SingleCopyGisin.PairFrame.exists_label_one_basis_for_bra
