module

public import RankEq7Chain

@[expose] public section

namespace SingleCopyGisin
open HighRank
open scoped BigOperators

def complexPair (u : Fin 2 → ℝ) (j : Fin 2) : ℂ := u j

theorem complexPair_norm_eq (u : Fin 2 → ℝ) (h : (u 0)^2+(u 1)^2 = 1) :
    ‖complexPair u 0‖^2+‖complexPair u 1‖^2 = 1 := by
  simpa only [complexPair,Complex.norm_real,Real.norm_eq_abs,sq_abs] using h

noncomputable def equalArcOutcome {k : ℕ} (a b : Fin k) (hab : a ≠ b) (u : Fin 2 → ℝ)
    (h : (u 0)^2+(u 1)^2 = 1) : ProjectiveOutcome k :=
  ⟨pairBasis a b hab (eq7UnitBasis (complexPair u) (complexPair_norm_eq u h)),a⟩

theorem equalArcOutcome_ray {k : ℕ} (a b : Fin k) (hab : a ≠ b) (u : Fin 2 → ℝ)
    (h : (u 0)^2+(u 1)^2 = 1) :
    (equalArcOutcome a b hab u h).ray = eq7Embed a b (complexPair u) := by
  change (fun x => (pairBasis a b hab (eq7UnitBasis (complexPair u) _)).coef x a) = _
  rw [pairBasis_col_a,eq7UnitBasis_ray]

theorem equalArcOutcome_cost {k : ℕ} (p : Fin k → ℝ) (a b : Fin k) (hab : a ≠ b)
    (he : p a = p b) (u v : Fin 2 → ℝ) (hu : (u 0)^2+(u 1)^2 = 1) (hv : (v 0)^2+(v 1)^2 = 1) :
    schmidtCost p (eq7Embed a b (complexPair u)) (equalArcOutcome a b hab v hv).1 a =
      ((p b)*(u 0*v 1-u 1*v 0))^2 / ((p b)*(u 0)^2+(p b)*(u 1)^2) := by
  dsimp only [equalArcOutcome]
  rw [schmidtCost_pair]
  simp only [congrFun (eq7UnitBasis_perp _ _) 0,congrFun (eq7UnitBasis_perp _ _) 1,eq7Perp,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,
    star_neg,star_star,complexPair,he,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [show (v 1 : ℂ) * ((p b : ℂ) * (u 0 : ℂ)) + -(v 0 : ℂ) * ((p b : ℂ) * (u 1 : ℂ)) =
      ((p b * (u 0*v 1-u 1*v 0) : ℝ) : ℂ) by push_cast; ring]
  simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs]

private theorem eq7_embed_left_comp {k : ℕ} (a b : Fin k) (hab : a ≠ b) (u : Fin 2 → ℝ)
    (h0 : u 0 = 0) (h1 : u 1 = 1) :
    eq7Embed a b (complexPair u) = unitCoord b := by
  funext j
  by_cases hja : j = a
  · subst j; simp [complexPair,unitCoord,h0,hab]
  · by_cases hjb : j = b <;> simp [eq7Embed,complexPair,unitCoord,h1,hja,hjb,hab.symm]

private theorem eq7_embed_right_comp {k : ℕ} (a b : Fin k) (hab : a ≠ b) (u : Fin 2 → ℝ)
    (h0 : u 0 = 1) (h1 : u 1 = 0) :
    eq7Embed a b (complexPair u) = unitCoord a := by
  funext j
  by_cases hja : j = a
  · subst j; simp [complexPair,unitCoord,h0]
  · by_cases hjb : j = b <;> simp [eq7Embed,complexPair,unitCoord,h1,hja,hjb,hab.symm]

theorem eq7_physical_equal_chain {k : ℕ} (p : Fin k → ℝ) (a b : Fin k) (hab : a ≠ b)
    (hq : 0 < p b) (he : p a = p b) (ε : ℝ) (hε : 0 < ε) :
    ∃ (N : ℕ) (R : ℕ → ProjectiveOutcome k), 0 < N ∧
      R 0 = schmidtEndpoint b ∧ R N = schmidtEndpoint a ∧
      (∀ j ≤ N, 0 < schmidtMass p (R j).ray) ∧
      (∑ j ∈ Finset.range N, (R j).cost p (R (j+1))) < ε := by
  obtain ⟨N,v,hN,hi₀,hi₁,ht₀,ht₁,hn,hcost⟩ := eq7_equal_exact_endpoints (p b) ε hq hε
  let r (j : ℕ) : ProjectiveOutcome k :=
    if j=0 then schmidtEndpoint b else if j=N then schmidtEndpoint a else equalArcOutcome a b hab (v j) (hn j)
  have r0 : r 0 = schmidtEndpoint b := by simp [r]
  have rN : r N = schmidtEndpoint a := by simp [r,hN.ne']
  have Hr (j : ℕ) : (r j).ray = eq7Embed a b (complexPair (v j)) := by
    by_cases hj : j=0
    · subst j
      rw [r0,eq7_embed_left_comp a b hab _ hi₀ hi₁]
      rfl
    · by_cases hlast : j=N
      · subst j
        rw [rN,eq7_embed_right_comp a b hab _ ht₀ ht₁]
        rfl
      · simp only [r,if_neg hj,if_neg hlast,equalArcOutcome_ray]
  refine ⟨N,r,hN,r0,rN,?_,?_⟩
  · intro j _
    rw [Hr,eq7_embed_mass p a b hab,he,← mul_add,complexPair_norm_eq _ (hn j),mul_one]
    exact hq
  have hcostj (j : ℕ) : (r j).cost p (r (j+1)) =
      ((p b)*(v j 0*v (j+1) 1-v j 1*v (j+1) 0))^2 /
        ((p b)*(v j 0)^2+(p b)*(v j 1)^2) := by
    unfold ProjectiveOutcome.cost
    rw [Hr]
    let s := equalArcOutcome a b hab (v (j+1)) (hn (j+1))
    have hs : (r (j+1)).ray = s.ray := (Hr _).trans (equalArcOutcome_ray _ _ _ _ _).symm
    rw [schmidtCost_eq_of_target_ray p _ (r (j+1)).1 s.1 (r (j+1)).2 s.2 hs]
    exact equalArcOutcome_cost p a b hab he (v j) (v (j+1)) (hn j) (hn (j+1))
  simp_rw [hcostj]
  exact hcost

/-- Physical Eq. (7) for every positive nonleading Schmidt weight, equal
weights included. The start and finish reuse the actual computational
basis setting, with outcomes b and a respectively. -/
theorem eq7_physical_chain {k : ℕ} (p : Fin k → ℝ) (a b : Fin k) (hab : a ≠ b)
    (hq : 0 < p b) (hp : p b ≤ p a) (ε : ℝ) (hε : 0 < ε) :
    ∃ (N : ℕ) (R : ℕ → ProjectiveOutcome k), 0 < N ∧
      R 0 = schmidtEndpoint b ∧ R N = schmidtEndpoint a ∧
      (∀ j ≤ N, 0 < schmidtMass p (R j).ray) ∧
      (∑ j ∈ Finset.range N, (R j).cost p (R (j+1))) < ε := by
  rcases lt_or_eq_of_le hp with h | h
  · exact eq7_physical_strict_chain p a b hab hq h ε hε
  · exact eq7_physical_equal_chain p a b hab hq h.symm ε hε

end SingleCopyGisin
#print axioms SingleCopyGisin.eq7_physical_chain
