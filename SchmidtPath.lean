module

public import Eq7Target
public import StageAssembly
public import BasisTransfer
public import RankAllDAlign

@[expose] public section

namespace SingleCopyGisin
open scoped BigOperators
set_option linter.unusedSectionVars false
open HighRank

noncomputable def qubitDiagAmplitude (p : Fin 2 → ℝ) (U V : Basis 2) (a b : Fin 2) : ℂ :=
  ∑ i, star (U.coef i a) * ((Real.sqrt (p i) : ℂ) * star (V.coef i b))

noncomputable def prepareRay (p : Fin 2 → ℝ) (v : Fin 2 → ℂ) (x : Fin 2) : ℂ :=
  ((Real.sqrt (p x) : ℂ) * star (v x)) / (Real.sqrt (schmidtMass p v) : ℂ)

private theorem prepareRay_normsq (p : Fin 2 → ℝ) (hp : ∀ i, 0 ≤ p i) (V : ProjectiveOutcome 2)
    (hm : 0 < schmidtMass p V.ray) (x : Fin 2) :
    ‖prepareRay p V.ray x‖^2 = p x * ‖V.ray x‖^2 / schmidtMass p V.ray := by
  unfold prepareRay
  rw [norm_div,norm_mul,norm_star,div_pow,mul_pow,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (hp x),Real.sq_sqrt hm.le]

theorem prepareRay_unit (p : Fin 2 → ℝ) (hp : ∀ i, 0 ≤ p i) (V : ProjectiveOutcome 2)
    (hm : 0 < schmidtMass p V.ray) :
    ‖prepareRay p V.ray 0‖^2+‖prepareRay p V.ray 1‖^2 = 1 := by
  rw [prepareRay_normsq p hp V hm,prepareRay_normsq p hp V hm,← add_div]
  have h : p 0 * ‖V.ray 0‖^2 + p 1 * ‖V.ray 1‖^2 = schmidtMass p V.ray := by
    rw [schmidtMass,Fin.sum_univ_two]
  rw [h,div_self hm.ne']

noncomputable def prepareBasis (p : Fin 2 → ℝ) (hp : ∀ i, 0 ≤ p i) (V : ProjectiveOutcome 2)
    (hm : 0 < schmidtMass p V.ray) : Basis 2 :=
  eq7UnitBasis (prepareRay p V.ray) (prepareRay_unit p hp V hm)

theorem source_mismatch_zero (p : Fin 2 → ℝ) (hp : ∀ i, 0 ≤ p i) (V : ProjectiveOutcome 2)
    (hm : 0 < schmidtMass p V.ray) :
    qubitDiagAmplitude p (prepareBasis p hp V hm) V.1 1 V.2 = 0 := by
  have hh := (prepareBasis p hp V hm).inner 1 0
  simp only [if_neg (by decide : (1 : Fin 2) ≠ 0)] at hh
  have h0 (i : Fin 2) : (prepareBasis p hp V hm).coef i 0 = prepareRay p V.ray i :=
    congrFun (eq7UnitBasis_ray _ _) i
  simp_rw [h0,prepareRay,← mul_div_assoc,← Finset.sum_div] at hh
  exact (div_eq_zero_iff.mp hh).resolve_right (by exact_mod_cast (Real.sqrt_pos.mpr hm).ne')

theorem next_mismatch_cost (p : Fin 2 → ℝ) (hp : ∀ i, 0 ≤ p i) (V W : ProjectiveOutcome 2)
    (hm : 0 < schmidtMass p V.ray) :
    ‖qubitDiagAmplitude p (prepareBasis p hp V hm) W.1 0 (1-W.2)‖^2 = V.cost p W := by
  have h0 (i : Fin 2) : (prepareBasis p hp V hm).coef i 0 = prepareRay p V.ray i :=
    congrFun (eq7UnitBasis_ray _ _) i
  have hAmp : qubitDiagAmplitude p (prepareBasis p hp V hm) W.1 0 (1-W.2) =
      ambientDiagInner p (fun i => W.1.coef i (1-W.2)) V.ray /
        (Real.sqrt (schmidtMass p V.ray) : ℂ) := by
    unfold qubitDiagAmplitude ambientDiagInner
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [h0,prepareRay,star_div₀,star_mul,star_star]; simp only [show ∀ r : ℝ, star (r : ℂ) = (r : ℂ) from Complex.conj_ofReal]
    have hq : (Real.sqrt (p i) : ℂ) * (Real.sqrt (p i) : ℂ) = (p i : ℂ) := by
      rw [← pow_two,← Complex.ofReal_pow,Real.sq_sqrt (hp i)]
    calc
      _ = (star (W.1.coef i (1-W.2)) * (((Real.sqrt (p i) : ℂ)*(Real.sqrt (p i) : ℂ)) * V.ray i)) /
          (Real.sqrt (schmidtMass p V.ray) : ℂ) := by ring
      _ = _ := by rw [hq]
  rw [hAmp,norm_div,div_pow,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt hm.le]
  unfold ProjectiveOutcome.cost schmidtCost
  have hU : ((Finset.univ : Finset (Fin 2)).erase W.2) = {1-W.2} := by
    generalize W.2 = b; fin_cases b <;> decide
  rw [hU,Finset.sum_singleton]


private theorem basis_ext_coeff {k : ℕ} (U V : Basis k) (h : U.coef = V.coef) : U = V := by
  cases U; cases V; cases h; rfl

theorem basisComp_computational_right {k : ℕ} (U : Basis k) :
    basisComp U (computationalBasis k) = U := by
  classical
  have h : (basisComp U (computationalBasis k)).coef = U.coef := by
    funext x b
    simp [basisComp,computationalBasis,unitCoord,mul_ite,Finset.sum_ite_eq']
  exact basis_ext_coeff _ _ h

theorem basisComp_relative_qubit (V W : Basis 2) :
    basisComp V (basisComp (basisAdjQubit V) W) = W := by
  classical
  have h : (basisComp V (basisComp (basisAdjQubit V) W)).coef = W.coef := by
    funext x b
    change (∑ c, V.coef x c * ∑ t, star (V.coef t c) * W.coef t b) = W.coef x b
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul,basis_row_inner,ite_mul,one_mul,zero_mul]
    simp
  exact basis_ext_coeff _ _ h

section Physical
variable {I : Type} [Fintype I] [DecidableEq I]

structure PairSchmidtChart (F : PairFrame (I := I) (fun _ => Basis 2)) (P : BinTable (I := I) (fun _ => Basis 2)) where
  weight : Fin 2 → ℝ
  nonzero : 0 < weight 1
  ordered : weight 1 ≤ weight 0
  left : Basis 2
  right : Basis 2
  identity : ∀ U V a b, P (F.inputAt (basisComp left U) (basisComp right V)) (F.outcomeAt a b) =
    ‖qubitDiagAmplitude weight U V a b‖^2

namespace PairSchmidtChart
variable {F : PairFrame (I := I) (fun _ => Basis 2)} {P : BinTable (I := I) (fun _ => Basis 2)} (S : PairSchmidtChart F P)
include S F P

theorem nonneg (j : Fin 2) : 0 ≤ S.weight j := by
  have H₀ : 0 ≤ S.weight 0 := S.nonzero.le.trans S.ordered
  have H₁ : 0 ≤ S.weight 1 := S.nonzero.le
  fin_cases j
  · exact H₀
  · exact H₁

def canonicalEvent : OpenEvent (I := I) (fun _ => Basis 2) (fun _ => Fin 2) := F.event S.left S.right 1

noncomputable def pathFrom (N : ℕ) (R : ℕ → ProjectiveOutcome 2) : F.Path where
  length := N
  aSetting j := basisComp S.left (prepareBasis S.weight S.nonneg (R j)
    (positive_qubit_schmidt_mass S.weight S.nonzero S.ordered _))
  bSetting j := basisComp S.right (R j).1
  aOutcome _ := 0
  bOutcome j := (R j).2

theorem path_zero (N : ℕ) (R : ℕ → ProjectiveOutcome 2) (j : ℕ) :
    (S.pathFrom N R).firstMismatch P j = 0 := by
  unfold PairFrame.Path.firstMismatch pathFrom
  rw [S.identity]
  change ‖qubitDiagAmplitude S.weight _ _ 1 (R j).2‖^2 = 0
  rw [source_mismatch_zero]
  simp

theorem path_cost (N : ℕ) (R : ℕ → ProjectiveOutcome 2) (j : ℕ) :
    (S.pathFrom N R).nextMismatch P j = (R j).cost S.weight (R (j+1)) := by
  unfold PairFrame.Path.nextMismatch pathFrom
  rw [S.identity]
  exact next_mismatch_cost S.weight S.nonneg (R j) (R (j+1)) _

theorem event_matches_of_endpoint (N : ℕ) (R : ℕ → ProjectiveOutcome 2)
    (j : ℕ) (V : Basis 2) (b : Fin 2) (hR : R j = (V,b)) :
    ((S.pathFrom N R).Event j).Matches (F.event S.left (basisComp S.right V) b) := by
  refine ⟨rfl,?_,?_⟩
  · intro i hi
    have H : (R j).1 = V := congrArg Prod.fst hR
    change F.inputAt _ (basisComp S.right (R j).1) i =
      F.inputAt S.left (basisComp S.right V) i
    rw [H, F.inputAt_first _ _, F.inputAt_first S.left]
    exact (replaceSite_ne _ _ _ _ hi).trans (replaceSite_ne _ _ _ _ hi).symm
  · intro i _
    have H : (R j).2 = b := congrArg Prod.snd hR
    change F.outcomeAt 0 (R j).2 i = F.outcomeAt 0 b i
    rw [H]

theorem event_matches_start (N : ℕ) (R : ℕ → ProjectiveOutcome 2)
    (hR : R 0 = schmidtEndpoint 1) :
    ((S.pathFrom N R).Event 0).Matches S.canonicalEvent := by
  rw [show S.canonicalEvent = F.event S.left (basisComp S.right (computationalBasis 2)) 1 by
    rw [basisComp_computational_right]; rfl]
  exact S.event_matches_of_endpoint N R 0 _ _ hR

theorem closed_path (ε : ℝ) (hε : 0 < ε) :
    ∃ V : F.Path, (V.Event 0).Matches S.canonicalEvent ∧
      2 ≤ V.length ∧ V.bSetting V.length = V.bSetting 0 ∧
      V.bOutcome V.length = 1 - V.bOutcome 0 ∧
      (∀ j < V.length, V.firstMismatch P j = 0) ∧
      ∑ j ∈ Finset.range V.length, V.nextMismatch P j < ε := by
  obtain ⟨N,R,hN,h₀,hend,_,hc⟩ := eq7_physical_chain (k := 2) S.weight 0 1 (by decide)
    S.nonzero S.ordered ε hε
  -- Insert one repeated starting setting if necessary; this costs zero.
  let R' (j : ℕ) := R (j-1)
  let V := S.pathFrom (N+1) R'
  have hN' : R' (N+1) = schmidtEndpoint 0 := by simpa [R'] using hend
  refine ⟨V,S.event_matches_start _ _ (by simpa [R'] using h₀),by change 2 ≤ N+1; omega,
    ?_,?_,fun j _ => S.path_zero _ _ j,?_⟩
  · change basisComp S.right (R' (N+1)).1 = basisComp S.right (R' 0).1
    rw [hN',show R' 0 = schmidtEndpoint 1 by simpa [R'] using h₀]; rfl
  · change (R' (N+1)).2 = 1 - (R' 0).2
    rw [hN',show R' 0 = schmidtEndpoint 1 by simpa [R'] using h₀]; decide
  · simp_rw [show ∀ j, V.nextMismatch P j = (R' j).cost S.weight (R' (j+1)) from
      S.path_cost _ _]
    change (∑ j ∈ Finset.range (N+1), (R' j).cost S.weight (R' (j+1))) < ε
    rw [Finset.sum_range_succ']
    simp only [R',Nat.add_sub_cancel, Nat.zero_sub, Nat.sub_self]
    have hz : (R 0).cost S.weight (R 0) = 0 := by
      rw [h₀, ProjectiveOutcome.cost,schmidtCost]
      have hErase : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
      change (∑ y ∈ (Finset.univ : Finset (Fin 2)).erase 1,
        ‖ambientDiagInner S.weight (fun x => (computationalBasis 2).coef x y)
          (schmidtEndpoint 1).ray‖^2 / schmidtMass S.weight (schmidtEndpoint 1).ray) = 0
      rw [hErase,Finset.sum_singleton]
      simp [ambientDiagInner,schmidtEndpoint,ProjectiveOutcome.ray,computationalBasis,unitCoord,
        Fin.sum_univ_two]
    rwa [hz,add_zero]

theorem comparison_path (W : Basis 2) (b : Fin 2) (ε : ℝ) (hε : 0 < ε) :
    ∃ V : F.Path, (V.Event 0).Matches S.canonicalEvent ∧
      (V.Event V.length).Matches (F.event S.left W b) ∧
      (∀ j < V.length, V.firstMismatch P j = 0) ∧
      ∑ j ∈ Finset.range V.length, V.nextMismatch P j < ε := by
  let U := basisComp (basisAdjQubit S.right) W
  obtain ⟨N,R,_,h₀,hend,_,hc⟩ := eq7_physical_arbitrary_target
    S.weight S.nonzero S.ordered (U,b) ε hε
  let V := S.pathFrom N R
  refine ⟨V, S.event_matches_start _ _ h₀,?_,fun j _ => S.path_zero _ _ j,?_⟩
  · have H := S.event_matches_of_endpoint N R N U b hend
    change (V.Event N).Matches (F.event S.left (basisComp S.right U) b) at H
    rwa [basisComp_relative_qubit] at H
  · simpa only [show ∀ j, V.nextMismatch P j = (R j).cost S.weight (R (j+1)) from
        S.path_cost _ _] using! hc

def rotatedEvent : OpenEvent (I := I) (fun _ => Basis 2) (fun _ => Fin 2) :=
  ⟨F.second,F.inputAt S.left S.right,F.outcomeAt 1 1⟩

theorem schmidt_diag_weight (a b : Fin 2) :
    P (F.inputAt S.left S.right) (F.outcomeAt a b) =
      if a = b then S.weight b else 0 := by
  have H := S.identity (computationalBasis 2) (computationalBasis 2) a b
  rw [basisComp_computational_right,basisComp_computational_right] at H
  rw [H]
  fin_cases a <;> fin_cases b <;>
    simp [qubitDiagAmplitude,Fin.sum_univ_two,computationalBasis,unitCoord,norm_pow,
      Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (S.nonneg _)]

theorem canonical_mass : S.canonicalEvent.mass P = S.weight 1 := by
  unfold canonicalEvent
  rw [F.event_mass _ _ _ 1 _,S.schmidt_diag_weight,S.schmidt_diag_weight]
  simp [show (1 : Fin 2) - 1 = 0 by decide]

theorem rotated_mass : S.rotatedEvent.mass P = S.weight 1 := by
  unfold rotatedEvent
  rw [F.row_mass _ _ _ 1 1,S.schmidt_diag_weight,S.schmidt_diag_weight]
  simp [show (1 : Fin 2) - 1 = 0 by decide]

noncomputable def finishViaCanonical {e f : OpenEvent (I := I) (fun _ => Basis 2) (fun _ => Fin 2)}
    (h : e.Matches S.canonicalEvent) (k : f.Matches S.rotatedEvent) :
    SchmidtReachable P e f := by
  let x := F.inputAt S.left S.right
  let y := F.outcomeAt 1 1
  have hy₁ : y F.first = 1 := by simp [y,PairFrame.outcomeAt,F.distinct]
  have hy₂ : y F.second = 1 := by simp [y,PairFrame.outcomeAt]
  refine .swap x y F.first F.second (h.trans ⟨rfl,fun _ _ => rfl,?_⟩) k ?_ ?_
  · intro i hi
    change F.outcomeAt 0 1 i = F.outcomeAt 1 1 i
    rw [← F.replace_first_outcome 1 1]
    exact (replaceSite_ne _ _ _ _ hi).symm
  · intro u hu
    rw [hy₁] at hu
    change P x (replaceSite (F.outcomeAt 1 1) F.first u) = 0
    rw [← F.replace_first_outcome 1 1]
    have hz : replaceSite (replaceSite (F.outcomeAt 0 1) F.first 1) F.first u =
        replaceSite (F.outcomeAt 0 1) F.first u := by
      funext j; by_cases hj : j = F.first
      · subst j; simp
      · simp [hj]
    rw [hz,F.replace_first_outcome,S.schmidt_diag_weight,if_neg hu]
  · intro v hv
    rw [hy₂] at hv
    change P x (replaceSite (F.outcomeAt 1 1) F.second v) = 0
    rw [F.replace_second_outcome,S.schmidt_diag_weight,if_neg hv.symm]

/-- The geometric input is independent of epsilon. All auxiliary settings
    and all cut inequalities are constructed subsequently from it. -/
theorem stage_from_compatible_pair {e f : OpenEvent (I := I) (fun _ => Basis 2) (fun _ => Fin 2)}
    {b : I} (hf : F.first = e.active) (hb : F.second = b)
    (hOld : (F.event S.left (e.input F.second) (e.outcome F.second)).Matches e)
    (hNew : f.Matches S.canonicalEvent ∨ f.Matches S.rotatedEvent)
    (ε : ℝ) (hε : 0 < ε) : Nonempty (QubitStage P e f b ε) := by
  obtain ⟨V,hV,hVlen,hVc,hVo,hVz,hVcost⟩ := S.closed_path ε hε
  obtain ⟨W,hW,hOld',hWz,hWcost⟩ := S.comparison_path (e.input F.second) (e.outcome F.second) ε hε
  have hF : Nonempty (SchmidtReachable P (V.Event 0) f) := by
    rcases hNew with hNew | hNew
    · exact ⟨.same (hV.trans hNew.symm)⟩
    · exact ⟨S.finishViaCanonical hV hNew⟩
  obtain ⟨hF⟩ := hF
  exact ⟨⟨F,hf,hb,V,W,hW.trans hV.symm,hOld'.trans hOld,hF,hVlen,hVc,hVo,hVz,hWz,
    hVcost.le,hWcost.le⟩⟩

end PairSchmidtChart
end Physical
end SingleCopyGisin
