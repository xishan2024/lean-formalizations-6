module
public import PrivateTimeOrderedChain
public import PrivateTimeOrderedInclusion
public import GHZWitness

@[expose] public section
namespace SingleCopyGisin.TimeOrdered
open scoped BigOperators

section Global
variable {I : Type} [Fintype I] [DecidableEq I]
variable {X : I → Type}
local notation "A" => (fun _ : I => Fin 2)

theorem replaceSite_eq_update {D : I → Type} (x : Config D) (i : I) (v : D i) :
    replaceSite x i v = Function.update x i v := by
  funext j
  by_cases h : j = i
  · subst j
    simp
  · rw [replaceSite_ne _ _ _ _ h,Function.update_of_ne h]

theorem ghz_global_ordered_chain {p : Config X → Config A → ℝ} (h : OrderInvariantK2 p)
    (a : I) (base : Config X) (m : ℕ) (s : ℕ → X a)
    (t : (j : Apart a) → ℕ → X j)
    (hs : s 0 = base a) (ht : ∀ j, t j 0 = base j)
    (hend : ∀ j, t j (m+2) = t j 0) :
    (∑ u : Fin 2, p base (Function.update (fun _ => (0 : Fin 2)) a u)) ≤
      ∑ j : Apart a, ∑ k ∈ Finset.range (m+2),
        (p (ghzOverride base a j (s k) (t j k)) (ghzOverride (fun _ => (0 : Fin 2)) a j 1 0) +
         p (ghzOverride base a j (s k) (t j (k+1)))
           (ghzOverride (fun _ => (0 : Fin 2)) a j 0 (1-ghzLabel m (k+1)))) := by
  classical
  let B (Q : BinTable X) (j : Apart a) := ∑ k ∈ Finset.range (m+2),
      (Q (ghzOverride base a j (s k) (t j k)) (ghzOverride (fun _ => (0 : Fin 2)) a j 1 0) +
       Q (ghzOverride base a j (s k) (t j (k+1)))
         (ghzOverride (fun _ => (0 : Fin 2)) a j 0 (1-ghzLabel m (k+1))))
  let E : OpenEvent X A := ⟨a,base,fun _ => 0⟩
  change (∑ u : Fin 2, p base (Function.update (fun _ => (0 : Fin 2)) a u)) ≤ ∑ j, B p j
  have hE (Q : BinTable X) : E.mass Q = ∑ u : Fin 2, Q base (Function.update (fun _ => (0 : Fin 2)) a u) := by
    simp only [E,OpenEvent.mass_eq_sum,replaceSite_eq_update]
  rw [← hE p,E.sum_ordered_cut_mass h]
  have hbound (c : Cut I) : E.mass (h.contribution c) ≤ ∑ j, B (h.contribution c) j := by
    obtain ⟨j,hj⟩ := ghz_cut_has_partner a c
    let F : PairFrame X := ⟨a,j.val,Ne.symm j.property,base,fun _ => 0⟩
    let V : F.Path := ⟨m+2,s,t j,fun _ => 0,ghzLabel m⟩
    have hsep : Separates c.val F.first F.second := hj
    have hb : V.bOutcome V.length = 1 - V.bOutcome 0 := by simp [V,ghzLabel]
    have hc : V.bSetting V.length = V.bSetting 0 := hend j
    have H := V.separated_ordered_general h c hsep (by dsimp [V]; omega) hc hb
    have h0 : V.Event 0 = E := by
      unfold PairFrame.Path.Event PairFrame.event
      have hin : F.inputAt (s 0) (t j 0) = base := by
        rw [hs,ht]
        simp [PairFrame.inputAt,F,replaceSite_ident]
      have hout : F.outcomeAt 0 (ghzLabel m 0) = fun _ => 0 := by
        simp [PairFrame.outcomeAt,F,ghzLabel,replaceSite_ident]
      simp [V,hin,hout,F,E]
    have hcost : (∑ k ∈ Finset.range V.length,
      (V.firstMismatch (h.contribution c) k + V.nextMismatch (h.contribution c) k)) =
        B (h.contribution c) j := by
      apply Finset.sum_congr rfl
      intro k hk
      have hk' : k < m+2 := Finset.mem_range.mp hk
      have hzer : ghzLabel m k = 0 := if_neg hk'.ne
      simp [V,B,F,PairFrame.Path.firstMismatch,PairFrame.Path.nextMismatch,ghzOverride,
        PairFrame.inputAt,PairFrame.outcomeAt,replaceSite_eq_update,hzer]
    rw [h0,hcost] at H
    refine H.trans (Finset.single_le_sum (f := B (h.contribution c)) (fun j _ => ?_) (Finset.mem_univ j))
    unfold B
    exact Finset.sum_nonneg fun _ _ =>
      add_nonneg (h.contribution_nonneg c _ _) (h.contribution_nonneg c _ _)
  refine (Finset.sum_le_sum fun c _ => hbound c).trans_eq ?_
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  unfold B
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Finset.sum_add_distrib, ← h.represents]
end Global
theorem ghz_aligned_has_finite_ordered_witness {n : ℕ} (hn : 3 ≤ n)
    (ψ : PureState (fun _ : Fin n => 2)) (α β : ℂ) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hψ : ∀ z, ψ.amp z = GHZ.amp α β z) : HasFiniteOrderInvariantK2Witness ψ := by
  classical
  let a : Fin n := ⟨0,by omega⟩
  let m : ℕ := 4*(n-1)-1
  let N : ℕ := m+2
  have N_id : N = 4*(n-1)+1 := by dsimp [N,m]; omega
  have Npos : 0 < N := by omega
  have NR : 0 < (N : ℝ) := by exact_mod_cast Npos
  obtain ⟨x,hx,hbal,hA,hB⟩ := ghz_real_balanced_ray (n-2) (by omega) α β hα hβ
  let A : ℂ := (x.1:ℂ)^(n-2)*α
  let B : ℂ := (x.2:ℂ)^(n-2)*β
  let q : ℝ := ‖A‖^2
  have hq : 0 < q := pow_pos (norm_pos_iff.mpr hA) _
  let v (k : ℕ) : ℝ × ℝ := ghzPath x N k
  have v0 : v 0 = x := by simpa [v] using ghz_path_left NR x
  let idx (k : ℕ) : Fin N := if hk : k<N then ⟨k,hk⟩ else ⟨0,Npos⟩
  let z0 : Fin N := ⟨0,Npos⟩
  have hi0 : idx 0 = z0 := by simp [idx,z0,Npos]
  have hiN : idx (m+2) = z0 := by simp [idx,z0,show m+2 = N from rfl]
  have hi (k : ℕ) (hk : k < N) : (idx k).val = k := by simp [idx,hk]
  let phase (i : Fin n) (z : Fin 2) : ℂ := if i=a then ghzPhase A B z else 1
  have phaseNorm (i : Fin n) (z : Fin 2) : ‖phase i z‖^2=1 := by
    by_cases he : i=a <;> simp [phase,he,ghz_phase_norm A B hA hB]
  let menu (i : Fin n) (k : Fin N) : Basis 2 :=
    ghzBasis (phase i) (phaseNorm i) (v k.val) (ghz_path_norm NR x hx _)
  let p (s : Fin n → Fin N) (out : Fin n → Fin 2) :=
    born ψ (fun i => menu i (s i)) out
  refine ⟨fun _ => N,fun _ => Npos,menu,?_⟩
  rintro ⟨H⟩
  change OrderInvariantK2 p at H
  let base : Fin n → Fin N := fun _ => z0
  let bys : Fin n → Fin 2 := fun _ => 0
  have swap (j : Apart a) : a ≠ j.val := Ne.symm j.property
  have hbcalc (l : Fin n) (hl : l ≠ a) (t : Fin N) (e z : Fin 2) :
      (menu l t).coef z e = (ghzVec (ghzCol (v t.val) e) z : ℂ) := by
    simp [menu,ghzBasis,phase,hl]
  have hacalc (t : Fin N) (e : Fin 2) :
      ((menu a t).coef 0 e,(menu a t).coef 1 e) =
        ghzMatched A B (ghzCol (v t.val) e) := by
    simp [menu,ghzBasis,phase,ghzPhase,ghzMatched,ghzVec]
  have hpcalc (j : Apart a) (s t : Fin N) (u e : Fin 2) :
      p (ghzOverride base a j s t) (ghzOverride bys a j u e) =
        ‖ghzPairAmp A B (ghzMatched A B (ghzCol (v s.val) u))
          (ghzCol (v t.val) e)‖^2 := by
    unfold p
    rw [ghz_born_projected_pair ψ α β hψ a j (swap j) _ _ (ghzVec x) ?_ (ghzCol (v t.val) e) ?_]
    · simp only [ghzOverride,Function.update_of_ne (swap j),Function.update_self, hacalc]
      rfl
    · intro l hl hl' zz
      simp only [ghzOverride, Function.update_of_ne hl, Function.update_of_ne hl']
      rw [hbcalc l hl]
      simp [base,bys,z0,v0,ghzCol]
    · intro zz
      simp only [ghzOverride,Function.update_self]
      exact hbcalc j.val j.property t e zz
  have hleft :
      (∑ u : Fin 2, p base (Function.update bys a u)) = q := by
    have hex : ∃ j : Apart a, True := by
      let b : Fin n := ⟨1,by omega⟩
      have hba : b ≠ a := by intro e; have h := congrArg Fin.val e; change 1 = 0 at h; omega
      exact ⟨⟨b,hba⟩,trivial⟩
    obtain ⟨j,_⟩ := hex
    have hs : ghzOverride base a j z0 z0 = base := by
      unfold ghzOverride
      have h₁ : Function.update base a z0 = base := Function.update_eq_self a base
      rw [h₁]
      exact Function.update_eq_self j.val base
    have hu (u : Fin 2) : ghzOverride bys a j u 0 = Function.update bys a u := by
      have h0 : (Function.update bys a u) j.val = 0 :=
        Function.update_of_ne (β := fun _ : Fin n => Fin 2) j.property u bys
      exact (congrArg (Function.update (Function.update bys a u) j.val) h0.symm).trans
        (Function.update_eq_self j.val _)
    calc
      _ = ∑ u : Fin 2, p (ghzOverride base a j z0 z0) (ghzOverride bys a j u 0) := by simp [hs,hu]
      _ = q := by
        simp only [hpcalc,z0,v0,ghzCol,if_true]
        exact ghz_pair_center_marginal A B hA hB hbal x hx
  have hns := ghz_global_ordered_chain H a base m idx (fun _ => idx)
    (by simpa [base] using hi0) (fun _ => by simpa [base] using hi0) (fun _ => hiN.trans hi0.symm)
  have localCost (j : Apart a) (k : ℕ) (hk : k<N) :
        p (ghzOverride base a j (idx k) (idx k)) (ghzOverride bys a j 1 0) +
         p (ghzOverride base a j (idx k) (idx (k+1)))
           (ghzOverride bys a j 0 (1-ghzLabel m (k+1))) ≤ 4*q/(N:ℝ)^2 := by
    rw [hpcalc,hpcalc,hi k hk]
    norm_num [ghzCol] 
    rw [ghz_matched_pair_zero A B hA hB hbal,norm_zero,zero_pow (by decide),zero_add]
    have hvnext : ghzCol (v (idx (k+1)).val) (1-ghzLabel m (k+1)) = ghzPerp (v (k+1)) := by
      by_cases he : k+1 = N
      · have he' : k+1=m+2 := he
        rw [he',hiN]
        change ghzCol (v 0) (1-ghzLabel m (m+2)) = ghzPerp (v N)
        rw [v0]
        simpa [ghzLabel,ghzCol,v] using (ghz_path_right_perp NR x).symm
      · have hlt : k+1<N := by omega
        rw [hi _ hlt]
        simp [ghzLabel,ghzCol,he,show m+2=N from rfl]
    change ‖ghzPairAmp A B (ghzMatched A B (v k))
      (ghzCol (v (idx (k+1)).val) (1-ghzLabel m (k+1)))‖^2 ≤ _
    rw [hvnext,ghz_matched_pair_cost A B hA hB hbal]
    have hdet : (ghzDet (v k) (v (k+1)))^2 =
      (ghzDet (ghzUnit N k) (ghzUnit N ((k:ℝ)+1)))^2 := by
      simpa [v,Nat.cast_succ] using ghz_path_det_sq (N := (N:ℝ)) x hx k
    rw [hdet]
    exact ghz_unit_cost_upper NR hq.le _
  have hcard : Fintype.card (Apart a) = n-1 := by
    simp [Apart]
  change (∑ u : Fin 2, p base (Function.update bys a u)) ≤ _ at hns
  rw [hleft] at hns
  have hbnd : q ≤ ((n-1:ℕ):ℝ)*(N:ℝ)*(4*q/(N:ℝ)^2) := by
    refine hns.trans ?_
    calc
      _ ≤ ∑ _j : Apart a, ∑ _k ∈ Finset.range (m+2), 4*q/(N:ℝ)^2 := by
        exact Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun k hk =>
          localCost j k (Finset.mem_range.mp hk)))
      _ = _ := by simp [hcard,← show N = m+2 from rfl,mul_assoc]
  rw [mul_assoc (((n-1:ℕ):ℝ)) (N:ℝ), ← mul_div_assoc, ← mul_div_assoc,
      le_div_iff₀ (show 0 < (N:ℝ)^2 by positivity)] at hbnd
  have hNR : (N:ℝ)=4*((n-1:ℕ):ℝ)+1 := by rw [N_id]; push_cast; rfl
  have hdiff : q*(N:ℝ)^2-((n-1:ℕ):ℝ)*(N:ℝ)*(4*q) = q*N := by
    rw [hNR]; ring
  linarith [mul_pos hq NR]


#print axioms ghz_aligned_has_finite_ordered_witness
end SingleCopyGisin.TimeOrdered
