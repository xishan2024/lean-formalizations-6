module

public import ChainEvents
public import DirectedChain
public import RankCutDelete

@[expose] public section

namespace SingleCopyGisin
open scoped BigOperators
variable {I : Type} [Fintype I] [DecidableEq I]
variable {X : I → Type}
local notation "A" => (fun _ : I => Fin 2)
abbrev BinTable (X : I → Type) := Config X → Config A → ℝ

structure PairFrame (X : I → Type) where
  first : I
  second : I
  distinct : first ≠ second
  input : Config X
  outcome : Config A

namespace PairFrame
variable (F : PairFrame X)

def inputAt (u : X F.first) (v : X F.second) : Config X :=
  replaceSite (replaceSite F.input F.first u) F.second v

def outcomeAt (a b : Fin 2) : Config A :=
  replaceSite (replaceSite F.outcome F.first a) F.second b

def event (u : X F.first) (v : X F.second) (b : Fin 2) : OpenEvent X A :=
  ⟨F.first,F.inputAt u v,F.outcomeAt 0 b⟩

theorem replace_first_outcome (a b : Fin 2) :
    replaceSite (F.outcomeAt 0 b) F.first a = F.outcomeAt a b := by
  funext j
  by_cases h₁ : j = F.first
  · subst j; simp [outcomeAt,F.distinct]
  · by_cases h₂ : j = F.second
    · subst j; simp [outcomeAt,F.distinct.symm]
    · simp [outcomeAt,h₁,h₂]

theorem replace_second_outcome (a b v : Fin 2) :
    replaceSite (F.outcomeAt a b) F.second v = F.outcomeAt a v := by
  funext j
  by_cases h : j = F.second
  · subst j; simp [outcomeAt]
  · simp [outcomeAt,h]

theorem inputAt_first (u : X F.first) (v : X F.second) :
    F.inputAt u v = replaceSite (replaceSite F.input F.second v) F.first u := by
  funext j
  by_cases h₁ : j = F.first
  · subst j; simp [inputAt,F.distinct]
  · by_cases h₂ : j = F.second
    · subst j; simp [inputAt,F.distinct.symm]
    · simp [inputAt,h₁,h₂]

theorem event_mass (Q : BinTable X) (u : X F.first) (v : X F.second) (a b : Fin 2) :
    (F.event u v b).mass Q =
      Q (F.inputAt u v) (F.outcomeAt a b) + Q (F.inputAt u v) (F.outcomeAt (1-a) b) := by
  rw [OpenEvent.mass_eq_binary _ _ a]
  dsimp [event]
  simp only [F.replace_first_outcome]

theorem row_mass (Q : BinTable X) (u : X F.first) (v : X F.second) (a b : Fin 2) :
    (⟨F.second,F.inputAt u v,F.outcomeAt a b⟩ : OpenEvent X A).mass Q =
      Q (F.inputAt u v) (F.outcomeAt a b) + Q (F.inputAt u v) (F.outcomeAt a (1-b)) := by
  rw [OpenEvent.mass_eq_binary _ _ b]
  dsimp
  simp only [F.replace_second_outcome]

theorem event_cut_independent {p : BinTable X} (M : NS2 p) (c : Cut I)
    (u w : X F.first) (v : X F.second) (b : Fin 2) :
    (F.event u v b).mass (M.cutWeight c) = (F.event w v b).mass (M.cutWeight c) := by
  unfold event
  rw [F.inputAt_first u v,F.inputAt_first w v]
  exact cut_open_mass_replace_setting M c _ _ _ _ _

/-- One directed conditional step, retaining the original Born mismatch as
    the only error in the new setting. The source mismatch is exactly zero. -/
theorem transfer_step {p : BinTable X} (M : NS2 p) (c : Cut I)
    (u : X F.first) (v w : X F.second) (a b k : Fin 2)
    (hzero : p (F.inputAt u v) (F.outcomeAt (1-a) b) = 0) :
    (F.event u v b).mass (M.cutWeight c) ≤ (F.event u w k).mass (M.cutWeight c) +
      p (F.inputAt u w) (F.outcomeAt a (1-k)) := by
  have H := cut_open_mass_replace_setting M c (replaceSite F.input F.first u)
    (F.outcomeAt a b) F.second v w
  change (⟨F.second,F.inputAt u v,F.outcomeAt a b⟩ : OpenEvent X A).mass (M.cutWeight c) =
    (⟨F.second,F.inputAt u w,F.outcomeAt a b⟩ : OpenEvent X A).mass (M.cutWeight c) at H
  rw [F.row_mass _ u v a b, F.row_mass _ u w a b] at H
  have H' := cut_open_mass_replace_setting M c (replaceSite F.input F.first u)
    (F.outcomeAt a k) F.second v w
  change (⟨F.second,F.inputAt u v,F.outcomeAt a k⟩ : OpenEvent X A).mass (M.cutWeight c) =
    (⟨F.second,F.inputAt u w,F.outcomeAt a k⟩ : OpenEvent X A).mass (M.cutWeight c) at H'
  rw [F.row_mass _ u v a k, F.row_mass _ u w a k] at H'
  have HR : M.cutWeight c (F.inputAt u v) (F.outcomeAt a b) ≤
      M.cutWeight c (F.inputAt u w) (F.outcomeAt a k) +
      M.cutWeight c (F.inputAt u w) (F.outcomeAt a (1-k)) := by
    have hB : k = b ∨ k = 1-b := by fin_cases k <;> fin_cases b <;> decide
    rcases hB with rfl | rfl
    · linarith [M.cutWeight_nonneg c (F.inputAt u v) (F.outcomeAt a (1-k))]
    · have hh : 1-(1-b) = b := by fin_cases b <;> decide
      rw [hh] at H' ⊢
      linarith [M.cutWeight_nonneg c (F.inputAt u v) (F.outcomeAt a (1-b))]
  rw [F.event_mass _ _ _ a b,F.event_mass _ _ _ a k]
  have hz : M.cutWeight c (F.inputAt u v) (F.outcomeAt (1-a) b) = 0 :=
    le_antisymm ((M.cutWeight_le c _ _).trans_eq hzero) (M.cutWeight_nonneg c _ _)
  linarith [M.cutWeight_le c (F.inputAt u w) (F.outcomeAt a (1-k)),
    M.cutWeight_nonneg c (F.inputAt u w) (F.outcomeAt (1-a) k)]

theorem pair_factor_left {c : Cut I} (Q : Component X A c)
    (ha : F.first ∈ c.val) (hb : F.second ∉ c.val) :
    ∃ (m : ℝ) (L : X F.first → Fin 2 → ℝ) (R : X F.second → Fin 2 → ℝ),
      0 ≤ m ∧ (∀ u a, 0 ≤ L u a) ∧ (∀ v b, 0 ≤ R v b) ∧
      (∀ u, L u 0 + L u 1 = 1) ∧ (∀ v, R v 0 + R v 1 = 1) ∧
      (∀ u v a b, Q.prob (F.inputAt u v) (F.outcomeAt a b) = m * (L u a * R v b)) := by
  classical
  let i : c.val := ⟨F.first,ha⟩
  let j : (c.valᶜ : Finset I) := ⟨F.second,Finset.mem_compl.mpr hb⟩
  let xl : (k : Apart i) → X k.val.val := fun k => F.input k.val.val
  let xr : (k : Apart j) → X k.val.val := fun k => F.input k.val.val
  let al : (k : Apart i) → Fin 2 := fun k => F.outcome k.val.val
  let ar : (k : Apart j) → Fin 2 := fun k => F.outcome k.val.val
  let s₀ := F.input F.first
  let t₀ := F.input F.second
  let L := spectatorResponse Q.left i xl al s₀ 0
  let R := spectatorResponse Q.right j xr ar t₀ 0
  let m := (∑ u : Fin 2, spectatorSlice Q.left i xl al s₀ u) *
    (∑ v : Fin 2, spectatorSlice Q.right j xr ar t₀ v)
  refine ⟨m,L,R,mul_nonneg (Finset.sum_nonneg fun u _ => Q.left.nonneg _ _)
    (Finset.sum_nonneg fun u _ => Q.right.nonneg _ _),
    (fun u a => spectatorResponse_nonneg _ _ _ _ _ _ _ _),
    (fun v b => spectatorResponse_nonneg _ _ _ _ _ _ _ _),?_,?_,?_⟩
  · intro u
    simpa only [Fin.sum_univ_two] using spectatorResponse_normalized Q.left i xl al s₀ u 0
  · intro v
    simpa only [Fin.sum_univ_two] using spectatorResponse_normalized Q.right j xr ar t₀ v 0
  · intro u v a b
    have hac : F.first ∉ (c.valᶜ : Finset I) := fun h => Finset.mem_compl.mp h ha
    have hbc : F.second ∈ (c.valᶜ : Finset I) := Finset.mem_compl.mpr hb
    apply spectator_component_pair_factor Q i j xl al xr ar s₀ u t₀ v
      (0 : Fin 2) a (0 : Fin 2) b
    · unfold inputAt
      rw [restrict_replaceSite_notMem _ hb,restrict_replaceSite_mem _ ha]
      rfl
    · unfold inputAt
      rw [restrict_replaceSite_mem _ hbc,restrict_replaceSite_notMem _ hac]
      rfl
    · unfold outcomeAt
      rw [restrict_replaceSite_notMem _ hb,restrict_replaceSite_mem _ ha]
      rfl
    · unfold outcomeAt
      rw [restrict_replaceSite_mem _ hbc,restrict_replaceSite_notMem _ hac]
      rfl

theorem pair_factor {c : Cut I} (Q : Component X A c)
    (hsep : Separates c.val F.first F.second) :
    ∃ (m : ℝ) (L : X F.first → Fin 2 → ℝ) (R : X F.second → Fin 2 → ℝ),
      0 ≤ m ∧ (∀ u a, 0 ≤ L u a) ∧ (∀ v b, 0 ≤ R v b) ∧
      (∀ u, L u 0 + L u 1 = 1) ∧ (∀ v, R v 0 + R v 1 = 1) ∧
      (∀ u v a b, Q.prob (F.inputAt u v) (F.outcomeAt a b) = m * (L u a * R v b)) := by
  rcases hsep with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact F.pair_factor_left Q ha hb
  · obtain ⟨m,L,R,hm,hL,hR,hLs,hRs,h⟩ := F.pair_factor_left Q.flip
      (Finset.mem_compl.mpr ha) (fun hv => Finset.mem_compl.mp hv hb)
    exact ⟨m,L,R,hm,hL,hR,hLs,hRs,fun u v a b => (Q.flip_prob _ _).symm.trans (h u v a b)⟩

end PairFrame
end SingleCopyGisin
