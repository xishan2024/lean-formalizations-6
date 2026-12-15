module

public import RankSingletonFactor
public import RankRefinement
public import RankNS2Condition

@[expose] public section

namespace SingleCopyGisin
open scoped BigOperators
open HighRank

variable {I : Type} [Fintype I] [DecidableEq I]
variable {X A : I → Type} [∀ i, Fintype (A i)]

abbrev SingletonTerms {P : Config X → Config A → ℝ} (M : NS2 P) (i : I) :=
  { l : Fin M.count // (M.cut l).val = {i} ∨ (M.cut l).valᶜ = {i} }

abbrev SingletonStrategies {P : Config X → Config A → ℝ} (M : NS2 P) (i : I) :=
  SingletonTerms M i × (X i → A i)

theorem NS2.singleton_deterministic_factor {P : Config X → Config A → ℝ} (M : NS2 P)
    (i : I) [Fintype (X i)] [DecidableEq (X i)] [DecidableEq (A i)]
    (xRef : Config (fun j : Apart i => X j.val)) (aRef : Config (fun j : Apart i => A j.val)) :
    ∃ (w : SingletonStrategies M i → ℝ)
      (R : SingletonStrategies M i → Box (fun j : Apart i => X j.val) (fun j : Apart i => A j.val)),
      (∀ z, 0 ≤ w z) ∧
      (∀ u b x a,
        (∑ z, if z.2 u = b then w z * (R z).prob x a else 0) =
          ∑ k, if (M.cut k).val = {i} ∨ (M.cut k).valᶜ = {i} then
            M.weight k * (M.box k).prob (joinAt i u x) (joinAt i b a) else 0) := by
  classical
  have HH (k : SingletonTerms M i) := (M.box k.val).factor_singleton
    (M.cut k.val) i k.property xRef aRef
  choose p r hp ht HM using HH
  let w (z : SingletonStrategies M i) := M.weight z.1.val * strategyWeight (p z.1) z.2
  let R (z : SingletonStrategies M i) := r z.1
  refine ⟨w,R,fun z => mul_nonneg (M.weight_nonneg _) (strategyWeight_nonneg _ (hp _) _),?_⟩
  intro u b x a
  rw [Fintype.sum_prod_type]
  have H (k : SingletonTerms M i) :
      (∑ t : X i → A i, if t u = b then w (k,t) * (R (k,t)).prob x a else 0) =
        M.weight k.val * (M.box k.val).prob (joinAt i u x) (joinAt i b a) := by
    rw [HM k]
    have E : (∑ t : X i → A i, if t u = b then w (k,t) * (R (k,t)).prob x a else 0) =
        (M.weight k.val * (r k).prob x a) *
          wm (strategyWeight (p k)) (fun t => t u = b) := by
      unfold wm
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      by_cases he : t u = b
      · simp only [he,if_true,w,R]
        ring
      · simp [he]
    rw [E,strategyWeight_marginal _ (ht k)]
    ring
  simp_rw [H]
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_subtype
  intro k
  simp

theorem singleton_cut_slice_le_total {P : Config X → Config A → ℝ} (M : NS2 P)
    (i : I) (u : X i) (b : A i)
    (x : Config (fun j : Apart i => X j.val)) (a : Config (fun j : Apart i => A j.val)) :
    (∑ k, if (M.cut k).val = {i} ∨ (M.cut k).valᶜ = {i} then
      M.weight k * (M.box k).prob (joinAt i u x) (joinAt i b a) else 0) ≤
      P (joinAt i u x) (joinAt i b a) := by
  classical
  rw [M.decomposes]
  exact Finset.sum_le_sum (fun k _ => by
    split
    · exact le_rfl
    · exact mul_nonneg (M.weight_nonneg _) ((M.box _).nonneg_prob _ _))

theorem singleton_cut_weight_from_strategy {P : Config X → Config A → ℝ} (M : NS2 P)
    (i : I) [Fintype (X i)] [DecidableEq (X i)] [DecidableEq (A i)]
    (w : SingletonStrategies M i → ℝ)
    (R : SingletonStrategies M i → Box (fun j : Apart i => X j.val) (fun j : Apart i => A j.val))
    (h : ∀ u b x a,
      (∑ z, if z.2 u = b then w z * (R z).prob x a else 0) =
        ∑ k, if (M.cut k).val = {i} ∨ (M.cut k).valᶜ = {i} then
          M.weight k * (M.box k).prob (joinAt i u x) (joinAt i b a) else 0)
    (u : X i) (b : A i) (x : Config (fun j : Apart i => X j.val)) :
    wm w (fun z => z.2 u = b) =
      ∑ k, if (M.cut k).val = {i} ∨ (M.cut k).valᶜ = {i} then
        M.weight k * (∑ a, (M.box k).prob (joinAt i u x) (joinAt i b a)) else 0 := by
  classical
  have HS :
        (∑ a : Config (fun j : Apart i => A j.val), ∑ z, if z.2 u = b then w z * (R z).prob x a else 0) =
          ∑ a : Config (fun j : Apart i => A j.val), ∑ k,
            if (M.cut k).val = {i} ∨ (M.cut k).valᶜ = {i} then
              M.weight k * (M.box k).prob (joinAt i u x) (joinAt i b a) else 0 :=
    Finset.sum_congr rfl (fun a _ => h u b x a)
  rw [Finset.sum_comm] at HS
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Config
    (fun j : Apart i => A j.val))))] at HS
  convert HS using 1
  · unfold wm
    apply Finset.sum_congr rfl
    intro z _
    by_cases H : z.2 u = b
    · simp [H,← Finset.mul_sum,(R z).total]
    · simp [H]
  · apply Finset.sum_congr rfl
    intro z _
    by_cases hz : (M.cut z).val = {i} ∨ (M.cut z).valᶜ = {i}
    · simp only [hz,if_true,Finset.mul_sum]
    · simp only [hz,if_false,Finset.sum_const_zero]


end SingleCopyGisin
#print axioms SingleCopyGisin.NS2.singleton_deterministic_factor

#print axioms SingleCopyGisin.singleton_cut_weight_from_strategy
