module

public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Tactic

@[expose] public section

namespace SingleCopyGisin.FiniteModels
open scoped BigOperators

/-- Fixed-length decomposition parameters form a compact space;
the displayed set keeps zero-weight terms for padding. -/
theorem compact_fixed_length {S T : Type*} [TopologicalSpace S] [CompactSpace S]
    [Fintype T] (n : ℕ) (g : S → T → ℝ) (hg : Continuous g) :
    IsCompact (Set.range (fun x : (stdSimplex ℝ (Fin n)) × (Fin n → S) =>
      fun j => ∑ i, x.1.val i * g (x.2 i) j)) := by
  apply isCompact_range
  apply continuous_pi
  intro j
  exact continuous_finset_sum _ fun i _ =>
    ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_apply j).comp (hg.comp ((continuous_apply i).comp continuous_snd)))

/-- A finite table in a convex hull needs at most one more hidden term
than its number of entries, regardless of whether generators were finite. -/
theorem small_convex_decomposition {T : Type} [Fintype T] (U : Set (T → ℝ))
    {p : T → ℝ} (hp : p ∈ convexHull ℝ U) :
    ∃ (J : Type) (hJ : Fintype J) (z : J → T → ℝ) (w : J → ℝ),
      letI := hJ
      Fintype.card J ≤ Fintype.card T + 1 ∧ Set.range z ⊆ U ∧
      (∀ j, 0 < w j) ∧ (∑ j, w j) = 1 ∧ (∑ j, w j • z j) = p := by
  obtain ⟨J, hJ, z, w, hU, hAI, hpos, hsum, hp'⟩ := eq_pos_convex_span_of_mem_convexHull hp
  letI := hJ
  refine ⟨J, hJ, z, w, ?_, hU, hpos, hsum, hp'⟩
  have h := hAI.card_le_finrank_succ
  have hsub : Module.finrank ℝ (vectorSpan ℝ (Set.range z)) ≤
      Module.finrank ℝ (T → ℝ) := Submodule.finrank_le _
  simpa using h.trans (Nat.add_le_add_right hsub 1)

#print axioms compact_fixed_length
#print axioms small_convex_decomposition

/-- The finite observable tables of mixtures of compact component strategies
are compact. This is the finite-menu closedness used for common cut models. -/
theorem compact_mixture_tables {S T : Type} [TopologicalSpace S] [CompactSpace S]
    [Fintype T] (g : S → T → ℝ) (hg : Continuous g) :
    IsCompact (convexHull ℝ (Set.range g)) := by
  classical
  let n := Fintype.card T + 1
  let P : ((stdSimplex ℝ (Fin n)) × (Fin n → S)) → T → ℝ :=
    fun x j => ∑ i, x.1.val i * g (x.2 i) j
  have hP : IsCompact (Set.range P) := compact_fixed_length n g hg
  suffices h : convexHull ℝ (Set.range g) = Set.range P by rw [h]; exact hP
  ext p
  constructor
  · intro hp
    obtain ⟨J,hJ,z,w,hn,hU,hpos,hsum,hz⟩ := small_convex_decomposition (Set.range g) hp
    letI := hJ
    have hchoose (j : J) : ∃ x, g x = z j := hU (Set.mem_range_self j)
    choose k hk using hchoose
    have hne : Nonempty S := by
      by_contra hno
      have hJ0 : IsEmpty J := ⟨fun j => hno ⟨k j⟩⟩
      simpa using hsum
    let k₀ : S := Classical.choice hne
    have he : Nonempty (J ↪ Fin n) := Function.Embedding.nonempty_of_card_le (by simpa [n] using hn)
    let e := Classical.choice he
    let W : Fin n → ℝ := Function.extend e w (fun _ => 0)
    let K : Fin n → S := Function.extend e k (fun _ => k₀)
    have W0 (i : Fin n) (hi : i ∉ Set.range e) : W i = 0 :=
      Function.extend_apply' _ _ _ hi
    have We : ∀ j, W (e j) = w j := e.injective.extend_apply _ _
    have Ke : ∀ j, K (e j) = k j := e.injective.extend_apply _ _
    have hW : W ∈ stdSimplex ℝ (Fin n) := by
      refine ⟨?_, ?_⟩
      · intro i
        by_cases hi : i ∈ Set.range e
        · obtain ⟨j,rfl⟩ := hi
          rw [We]
          exact (hpos j).le
        · rw [W0 i hi]
      · rw [← Fintype.sum_of_injective e e.injective w W W0 (fun j => (We j).symm)]
        exact hsum
    refine ⟨(⟨W,hW⟩,K), ?_⟩
    funext t
    change (∑ i, W i*g (K i) t) = p t
    rw [← Fintype.sum_of_injective e e.injective (fun j => w j*z j t)
      (fun i => W i*g (K i) t)]
    · have h := congrFun hz t
      simpa [Finset.sum_apply, smul_eq_mul] using h
    · intro i hi
      rw [W0 i hi, zero_mul]
    · intro j
      rw [We, Ke, hk]
  · rintro ⟨⟨w,k⟩,rfl⟩
    have h := (convex_convexHull ℝ (Set.range g)).sum_mem
      (t := Finset.univ) (w := w.val) (z := fun i => g (k i))
      (fun i _ => w.property.1 i) w.property.2
      (fun i _ => subset_convexHull ℝ (Set.range g) (Set.mem_range_self (k i)))
    convert h using 1
    ext t
    simp [P, Finset.sum_apply, smul_eq_mul]

#print axioms compact_mixture_tables


/-- A Nonsignalling-bilocal closed set cannot be reached by adding an
arbitrarily small normalized residual to its elements. -/
theorem mem_closed_of_arbitrarily_small_remainder {T : Type} (C : Set (T → ℝ))
    (hC : IsClosed C) (p : T → ℝ)
    (h : ∀ n : ℕ, ∃ q ∈ C, ∀ t, |q t - p t| ≤ 1 / ((n : ℝ) + 1)) : p ∈ C := by
  choose q hq hdist using h
  apply hC.mem_of_tendsto (f := q) (b := Filter.atTop)
  · apply tendsto_pi_nhds.mpr
    intro i
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1/ε)
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq]
    refine (hdist n i).trans_lt ((div_lt_iff₀ (by positivity)).2 ?_)
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hN' := (div_lt_iff₀ hε).mp hN
    nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hn')]
  · exact Filter.Eventually.of_forall hq

theorem mixture_remainder_bound {T : Type} (p q e : T → ℝ) (w : ℝ)
    (hw : 0 ≤ w) (hq : ∀ t, q t ∈ Set.Icc (0:ℝ) 1)
    (he : ∀ t, e t ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ t, p t = (1-w)*q t+w*e t) :
    ∀ t, |q t-p t| ≤ w := by
  intro t
  rw [h t, show q t - ((1-w)*q t+w*e t) = w*(q t-e t) by ring,
    abs_mul, abs_of_nonneg hw]
  apply mul_le_of_le_one_right hw
  rw [abs_le]
  constructor <;> linarith [(hq t).1,(hq t).2,(he t).1,(he t).2]

#print axioms mem_closed_of_arbitrarily_small_remainder
#print axioms mixture_remainder_bound


/-- Unit-box constraints and arbitrary closed affine equalities describe
a compact family of finite probability tables. -/
theorem compact_affine_tables {T J : Type} [Fintype T]
    (a : J → T → ℝ) (b : J → ℝ) :
    IsCompact {p : T → ℝ | (∀ i, p i ∈ Set.Icc (0:ℝ) 1) ∧
      ∀ j, ∑ i, a j i * p i = b j} := by
  let B : Set (T → ℝ) := {p | ∀ i, p i ∈ Set.Icc (0 : ℝ) 1}
  let H : Set (T → ℝ) := ⋂ j, {p | (∑ i, a j i * p i) = b j}
  have hB : IsCompact B := isCompact_pi_infinite (fun _ => isCompact_Icc)
  have hH : IsClosed H := by
    apply isClosed_iInter
    intro j
    exact isClosed_eq (continuous_finset_sum _ fun i _ =>
      continuous_const.mul (continuous_apply i)) continuous_const
  convert hB.inter_right hH using 1
  ext p
  simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, B, H]

#print axioms compact_affine_tables


/-- All finite nonsignalling normalization and marginal constraints are
equations of this form; matching outcome sets may vary with the constraint. -/
theorem compact_normalized_marginal_tables {X A J : Type} [Fintype X] [Fintype A]
    (left right : J → X) (keepL keepR : J → A → Bool) :
    IsCompact {p : (X × A) → ℝ | (∀ x a, p (x,a) ∈ Set.Icc (0:ℝ) 1) ∧
      (∀ x, ∑ a, p (x,a) = 1) ∧
      (∀ j, (∑ a, if keepL j a then p (left j,a) else 0) =
        ∑ a, if keepR j a then p (right j,a) else 0)} := by
  classical
  let coeff : X ⊕ J → X × A → ℝ := fun j xa =>
    match j with
    | .inl y => if y = xa.1 then 1 else 0
    | .inr j =>
      (if left j = xa.1 ∧ keepL j xa.2 then 1 else 0) -
        (if right j = xa.1 ∧ keepR j xa.2 then 1 else 0)
  let rhs : X ⊕ J → ℝ := fun j => j.elim (fun _ => 1) (fun _ => 0)
  have hNorm (p : X × A → ℝ) (x : X) :
      (∑ i, coeff (.inl x) i * p i) = ∑ a, p (x,a) := by
    rw [Fintype.sum_prod_type]
    simp only [coeff, ite_mul, one_mul, zero_mul, ← Finset.sum_ite_irrel]
    simp [Finset.sum_ite_eq']
  have hSelect (p : X × A → ℝ) (x : X) (keep : A → Bool) :
      (∑ i : X × A, (if x = i.1 ∧ keep i.2 then (1:ℝ) else 0) * p i) =
        ∑ a, if keep a then p (x,a) else 0 := by
    rw [Fintype.sum_prod_type]
    simp only [ite_mul, one_mul, zero_mul, ite_and, ← Finset.sum_ite_irrel]
    simp [Finset.sum_ite_eq']
  have hMarg (p : X × A → ℝ) (j : J) :
      (∑ i, coeff (.inr j) i * p i) =
        (∑ a, if keepL j a then p (left j,a) else 0) -
          ∑ a, if keepR j a then p (right j,a) else 0 := by
    simp only [coeff, sub_mul, Finset.sum_sub_distrib, hSelect]
  have hset : {p : X × A → ℝ | (∀ x a, p (x,a) ∈ Set.Icc (0:ℝ) 1) ∧
      (∀ x, ∑ a, p (x,a) = 1) ∧
      (∀ j, (∑ a, if keepL j a then p (left j,a) else 0) =
        ∑ a, if keepR j a then p (right j,a) else 0)} =
      {p | (∀ i, p i ∈ Set.Icc (0:ℝ) 1) ∧ ∀ j, ∑ i, coeff j i*p i = rhs j} := by
    ext p
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨hB,hN,hM⟩
      refine ⟨fun xa => hB xa.1 xa.2, ?_⟩
      intro j
      cases j with
      | inl x => simpa only [hNorm,rhs,Sum.elim_inl] using hN x
      | inr j => simp [rhs, hMarg, hM j]
    · rintro ⟨hB,h⟩
      refine ⟨fun x a => hB (x,a), fun x => ?_, fun j => ?_⟩
      · simpa only [hNorm, rhs, Sum.elim_inl] using h (.inl x)
      · exact sub_eq_zero.mp (by simpa only [hMarg, rhs, Sum.elim_inr] using h (.inr j))
  rw [hset]
  exact compact_affine_tables coeff rhs

#print axioms compact_normalized_marginal_tables


/-- Finite tagged cut families may have different left and right parameters.
Their union has compact convex hull in observable-table coordinates. -/
theorem compact_finite_cut_mixtures {T C : Type} [Fintype T] [Finite C]
    (S : C → Set (T → ℝ)) (hS : ∀ c, IsCompact (S c)) :
    IsCompact (convexHull ℝ (⋃ c, S c)) := by
  have hU : IsCompact (⋃ c, S c) := isCompact_iUnion hS
  let U : Set (T → ℝ) := ⋃ c, S c
  haveI : CompactSpace U := isCompact_iff_compactSpace.mp hU
  simpa only [Subtype.range_coe_subtype, Set.setOf_mem_eq] using
    (compact_mixture_tables (fun x : U => (x : T → ℝ)) continuous_subtype_val)

theorem compact_cut_product {L R T : Type} [TopologicalSpace L] [TopologicalSpace R]
    (A : Set L) (B : Set R) (hA : IsCompact A) (hB : IsCompact B)
    (left : L → T → ℝ) (right : R → T → ℝ)
    (hl : Continuous left) (hr : Continuous right) :
    IsCompact ((fun q : L × R => fun i => left q.1 i * right q.2 i) '' (A ×ˢ B)) := by
  apply (hA.prod hB).image
  apply continuous_pi
  intro i
  exact ((continuous_apply i).comp (hl.comp continuous_fst)).mul
    ((continuous_apply i).comp (hr.comp continuous_snd))

#print axioms compact_finite_cut_mixtures
#print axioms compact_cut_product

end SingleCopyGisin.FiniteModels
