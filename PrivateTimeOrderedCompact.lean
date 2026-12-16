module
public import PrivateTimeOrderedModel
public import ActualCutModels
public import RankNS2Condition

@[expose] public section
namespace SingleCopyGisin.TimeOrdered
open scoped BigOperators

section Compact
variable {I : Type} [Fintype I] [DecidableEq I]
variable (X A : I → Type) [∀ i, Fintype (X i)] [∀ i, Fintype (A i)]

structure PrefixTest (o : Order I) where
  length : ℕ
  left : Config X
  right : Config X
  agrees : restrict (o.prefix length) left = restrict (o.prefix length) right
  result : (i : o.prefix length) → A i

noncomputable def PrefixTest.keep {o : Order I} (j : PrefixTest X A o) (a : Config A) : Bool := by
  classical
  exact decide (restrict (o.prefix j.length) a = j.result)

def NormalizedOrderedFamily (o : Order I) : Set (TableCoord X A → ℝ) :=
  {p | (∀ x a, p (x,a) ∈ Set.Icc (0:ℝ) 1) ∧
    (∀ x, ∑ a, p (x,a) = 1) ∧ PrefixCausal o (fun x a => p (x,a))}

theorem normalizedOrderedFamily_isCompact (o : Order I) :
    IsCompact (NormalizedOrderedFamily X A o) := by
  classical
  let B := {p : TableCoord X A → ℝ | (∀ x a, p (x,a) ∈ Set.Icc (0:ℝ) 1) ∧
    (∀ x, ∑ a, p (x,a) = 1) ∧ ∀ j : PrefixTest X A o,
      (∑ a, if j.keep X A a then p (j.left,a) else 0) =
        ∑ a, if j.keep X A a then p (j.right,a) else 0}
  have hB : IsCompact B := FiniteModels.compact_normalized_marginal_tables
    (PrefixTest.left (X := X) (A := A)) (PrefixTest.right (X := X) (A := A))
    (PrefixTest.keep X A) (PrefixTest.keep X A)
  have hEq : NormalizedOrderedFamily X A o = B := by
    ext p
    simp only [NormalizedOrderedFamily, B, Set.mem_setOf_eq]
    constructor
    · rintro ⟨hB,hN,hn⟩
      refine ⟨hB,hN,fun j => ?_⟩
      simpa [PrefixTest.keep,marg] using hn j.length j.left j.right j.result j.agrees
    · rintro ⟨hB,hN,hn⟩
      refine ⟨hB,hN,fun k x y a h => ?_⟩
      simpa [PrefixTest.keep,marg] using hn ⟨k,x,y,h,a⟩
  rw [hEq]
  exact hB

omit [∀ i, Fintype (X i)] in
theorem orderedBox_coordinates_mem {o : Order I} (q : OrderedBox o X A) :
    (fun p : TableCoord X A => q.prob p.1 p.2) ∈ NormalizedOrderedFamily X A o := by
  refine ⟨?_, q.total, q.causal⟩
  intro x a
  refine ⟨q.nonneg x a, ?_⟩
  rw [← q.total x]
  exact Finset.single_le_sum (fun b _ => q.nonneg x b) (Finset.mem_univ a)

omit [∀ i, Fintype (X i)] in
def orderedBox_of_coordinates {o : Order I} (p : TableCoord X A → ℝ)
    (h : p ∈ NormalizedOrderedFamily X A o) : OrderedBox o X A :=
  ⟨fun x a => p (x,a), fun x a => (h.1 x a).1, h.2.1, h.2.2⟩

def orderedCutGenerator (c : Cut I) (o : LeftOrder c) (t : RightOrder c) :
    Set (TableCoord X A → ℝ) :=
  Set.range (fun q : OrderedComponent c o t X A => fun p => q.prob p.1 p.2)

theorem orderedCutGenerator_isCompact (c : Cut I) (o : LeftOrder c) (t : RightOrder c) :
    IsCompact (orderedCutGenerator X A c o t) := by
  let lx := fun i : c.val => X i
  let la := fun i : c.val => A i
  let rx := fun i : (c.valᶜ : Finset I) => X i
  let ra := fun i : (c.valᶜ : Finset I) => A i
  let l : (TableCoord lx la → ℝ) → TableCoord X A → ℝ :=
    fun q p => q (restrict c.val p.1, restrict c.val p.2)
  let r : (TableCoord rx ra → ℝ) → TableCoord X A → ℝ :=
    fun q p => q (restrict c.valᶜ p.1, restrict c.valᶜ p.2)
  have hl : Continuous l := continuous_pi (fun _ => continuous_apply _)
  have hr : Continuous r := continuous_pi (fun _ => continuous_apply _)
  have h := FiniteModels.compact_cut_product
    (NormalizedOrderedFamily lx la o) (NormalizedOrderedFamily rx ra t)
    (normalizedOrderedFamily_isCompact lx la o) (normalizedOrderedFamily_isCompact rx ra t) l r hl hr
  have he : orderedCutGenerator X A c o t =
      (fun q => fun i => l q.1 i*r q.2 i) '' (NormalizedOrderedFamily lx la o ×ˢ NormalizedOrderedFamily rx ra t) := by
    ext p
    constructor
    · rintro ⟨q,rfl⟩
      exact ⟨(fun i => q.left.prob i.1 i.2,fun i => q.right.prob i.1 i.2),
        ⟨orderedBox_coordinates_mem lx la q.left,orderedBox_coordinates_mem rx ra q.right⟩,rfl⟩
    · rintro ⟨⟨ql,qr⟩,⟨hql,hqr⟩,rfl⟩
      exact ⟨⟨orderedBox_of_coordinates lx la ql hql,orderedBox_of_coordinates rx ra qr hqr⟩,rfl⟩
  rw [he]
  exact h

def orderedCutHull (c : Cut I) (o : LeftOrder c) (t : RightOrder c) :
    Set (TableCoord X A → ℝ) :=
  convexHull ℝ (orderedCutGenerator X A c o t)

theorem orderedCutHull_isCompact (c : Cut I) (o : LeftOrder c) (t : RightOrder c) :
    IsCompact (orderedCutHull X A c o t) := by
  let U := orderedCutGenerator X A c o t
  haveI : CompactSpace U := isCompact_iff_compactSpace.mp (orderedCutGenerator_isCompact X A c o t)
  simpa only [orderedCutHull,Subtype.range_coe_subtype, Set.setOf_mem_eq] using
    (FiniteModels.compact_mixture_tables (fun x : U => (x : TableCoord X A → ℝ))
      continuous_subtype_val)

theorem mem_orderedCutHull_iff (c : Cut I) (o : LeftOrder c) (t : RightOrder c)
    (p : TableCoord X A → ℝ) :
    p ∈ orderedCutHull X A c o t ↔
      ∃ m : OrderedCutDecomposition c o t (fun x a => p (x,a)), ∑ k, m.weight k = 1 := by
  classical
  constructor
  · intro hp
    obtain ⟨J,hJ,z,w,hz,_,hw,hsum,hpw⟩ := eq_pos_convex_span_of_mem_convexHull hp
    letI := hJ
    have hz' (j : J) : ∃ q : OrderedComponent c o t X A,
        (fun p : TableCoord X A => q.prob p.1 p.2) = z j := hz (Set.mem_range_self j)
    choose qs hqs using hz'
    let e := Fintype.equivFin J
    refine ⟨{
      count := Fintype.card J
      weight := w ∘ e.symm
      weight_nonneg := fun j => (hw _).le
      component := fun j => qs (e.symm j)
      represents := ?_ },?_⟩
    · intro x a
      have h := congrFun hpw (x,a)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
      rw [← h, ← e.symm.sum_comp (fun j => w j * z j (x,a))]
      apply Finset.sum_congr rfl
      intro j _
      rw [← hqs (e.symm j)]
      rfl
    · simpa [Function.comp_def, e.symm.sum_comp] using hsum
  · rintro ⟨m,hM⟩
    have h := (convex_convexHull ℝ (orderedCutGenerator X A c o t)).sum_mem
      (t := Finset.univ) (w := m.weight)
      (z := fun j t => (m.component j).prob t.1 t.2)
      (fun j _ => m.weight_nonneg j) hM
      (fun j _ => subset_convexHull ℝ _
        (Set.mem_range_self (m.component j)))
    have he : p = ∑ j, m.weight j • (fun t : TableCoord X A => (m.component j).prob t.1 t.2) := by
      funext t
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact m.represents t.1 t.2
    exact he.symm ▸ h

/-- One normalized contribution table belongs to all fixed-order hulls. -/
def commonOrderCutHull (c : Cut I) : Set (TableCoord X A → ℝ) :=
  ⋂ o : LeftOrder c, ⋂ t : RightOrder c, orderedCutHull X A c o t

theorem commonOrderCutHull_isCompact (c : Cut I) :
    IsCompact (commonOrderCutHull X A c) := by
  obtain ⟨o,-⟩ := Order.exists_prefix (∅ : Finset c.val)
  obtain ⟨t,-⟩ := Order.exists_prefix (∅ : Finset (c.valᶜ : Finset I))
  have hclosed : IsClosed (commonOrderCutHull X A c) := by
    unfold commonOrderCutHull
    exact isClosed_iInter fun a => isClosed_iInter fun b => (orderedCutHull_isCompact X A c a b).isClosed
  exact (orderedCutHull_isCompact X A c o t).of_isClosed_subset hclosed
    (fun _ h => Set.mem_iInter.mp (Set.mem_iInter.mp h o) t)

#print axioms commonOrderCutHull_isCompact

theorem commonOrderCutHull_nonempty (c : Cut I) (a : Config A) :
    (commonOrderCutHull X A c).Nonempty := by
  let q : Component X A c :=
    ⟨fixedOutputBox (restrict c.val a),fixedOutputBox (restrict c.valᶜ a)⟩
  refine ⟨fun z => q.prob z.1 z.2,?_⟩
  apply Set.mem_iInter.mpr
  intro o
  apply Set.mem_iInter.mpr
  intro t
  exact subset_convexHull ℝ _ (Set.mem_range_self (OrderedComponent.ofComponent o t q))

theorem OrderInvariantK2.mass_nonneg {P : Config X → Config A → ℝ}
    (m : OrderInvariantK2 P) (c : Cut I) : 0 ≤ m.mass c := by
  obtain ⟨o,-⟩ := Order.exists_prefix (∅ : Finset c.val)
  obtain ⟨t,-⟩ := Order.exists_prefix (∅ : Finset (c.valᶜ : Finset I))
  rw [← m.ordered_mass c o t]
  exact Finset.sum_nonneg fun k _ => (m.ordered c o t).weight_nonneg k

theorem OrderInvariantK2.contribution_eq_zero {P : Config X → Config A → ℝ}
    (m : OrderInvariantK2 P) (c : Cut I) (h : m.mass c = 0) (x : Config X) (a : Config A) :
    m.contribution c x a = 0 := by
  obtain ⟨o,-⟩ := Order.exists_prefix (∅ : Finset c.val)
  obtain ⟨t,-⟩ := Order.exists_prefix (∅ : Finset (c.valᶜ : Finset I))
  let M := m.ordered c o t
  have ht : ∑ k, M.weight k = 0 := (m.ordered_mass c o t).trans h
  have h0 (k) : M.weight k = 0 := le_antisymm
    (ht ▸ Finset.single_le_sum (f := M.weight)
      (fun j _ => M.weight_nonneg j) (Finset.mem_univ k)) (M.weight_nonneg k)
  rw [M.represents]
  simp only [h0,zero_mul,Finset.sum_const_zero]

theorem OrderInvariantK2.normalized_contribution_mem {P : Config X → Config A → ℝ}
    (m : OrderInvariantK2 P) (c : Cut I) (h : 0 < m.mass c) :
    (fun z : TableCoord X A => m.contribution c z.1 z.2 / m.mass c) ∈ commonOrderCutHull X A c := by
  apply Set.mem_iInter.mpr
  intro o
  apply Set.mem_iInter.mpr
  intro t
  apply (mem_orderedCutHull_iff X A c o t _).mpr
  let M := m.ordered c o t
  refine ⟨{
    count := M.count
    weight := fun k => M.weight k / m.mass c
    weight_nonneg := fun k => div_nonneg (M.weight_nonneg k) h.le
    component := M.component
    represents := ?_},?_⟩
  · intro x a
    simp only
    rw [M.represents, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    exact mul_div_right_comm _ _ _
  · simp only
    rw [← Finset.sum_div,m.ordered_mass c o t,div_self h.ne']

noncomputable def commonMixture (z : (Cut I → ℝ) × (Cut I → TableCoord X A → ℝ))
    (j : TableCoord X A) : ℝ :=
  ∑ c, z.1 c * z.2 c j

def commonDomain : Set ((Cut I → ℝ) × (Cut I → TableCoord X A → ℝ)) :=
  (stdSimplex ℝ (Cut I)) ×ˢ Set.pi Set.univ (commonOrderCutHull X A)

theorem mem_commonMixture_iff (aRef : Config A) (P : TableCoord X A → ℝ) :
    P ∈ commonMixture X A '' commonDomain X A ↔
      Nonempty (OrderInvariantK2 (fun x a => P (x,a))) := by
  classical
  constructor
  · rintro ⟨⟨w,cs⟩,⟨hw,hcs⟩,rfl⟩
    have H (c : Cut I) (o : LeftOrder c) (t : RightOrder c) :
        ∃ M : OrderedCutDecomposition c o t (fun x a => cs c (x,a)), ∑ k, M.weight k = 1 :=
      (mem_orderedCutHull_iff X A c o t _).mp
        (Set.mem_iInter.mp (Set.mem_iInter.mp (hcs c (Set.mem_univ c)) o) t)
    choose M hM using H
    refine ⟨{
      contribution := fun c x a => w c * cs c (x,a)
      mass := w
      mass_total := hw.2
      ordered := fun c o t => {
        count := (M c o t).count
        weight := fun k => w c * (M c o t).weight k
        weight_nonneg := fun k => mul_nonneg (hw.1 c) ((M c o t).weight_nonneg k)
        component := (M c o t).component
        represents := fun x a => by
          rw [(M c o t).represents,Finset.mul_sum]
          simp only [mul_assoc] }
      ordered_mass := fun c o t => by
        simp only
        rw [← Finset.mul_sum,hM,mul_one]
      represents := fun _ _ => rfl }⟩
  · rintro ⟨m⟩
    choose q hq using fun c => commonOrderCutHull_nonempty X A c aRef
    let C (c : Cut I) : TableCoord X A → ℝ :=
      if m.mass c = 0 then q c else fun z => m.contribution c z.1 z.2 / m.mass c
    refine ⟨(m.mass,C),⟨⟨fun c => m.mass_nonneg X A c,m.mass_total⟩,?_⟩,?_⟩
    · intro c _
      change C c ∈ commonOrderCutHull X A c
      by_cases hz : m.mass c = 0
      · simpa only [C,hz,ite_true] using hq c
      · simpa only [C,hz,ite_false] using
          m.normalized_contribution_mem X A c (lt_of_le_of_ne (m.mass_nonneg X A c) (Ne.symm hz))
    · funext z
      rw [m.represents z.1 z.2]
      apply Finset.sum_congr rfl
      intro c _
      change m.mass c * C c z = m.contribution c z.1 z.2
      unfold C
      split
      · rw [‹m.mass c = 0›,zero_mul,m.contribution_eq_zero X A c (by assumption)]
      · field_simp

/-- Finite-menu closedness for the larger, order-invariant K₂ model.
The assumption is just a selectable outcome word for zero-weight cuts. -/
theorem compact_orderInvariantK2_tables (aRef : Config A) :
    IsCompact {p : TableCoord X A → ℝ |
      Nonempty (OrderInvariantK2 (fun x a => p (x,a)))} := by
  have he : commonMixture X A '' commonDomain X A =
      {p : TableCoord X A → ℝ | Nonempty (OrderInvariantK2 (fun x a => p (x,a)))} := by
    ext P
    exact mem_commonMixture_iff X A aRef P
  rw [← he]
  have hc : IsCompact (commonDomain X A) :=
    (isCompact_stdSimplex ℝ (Cut I)).prod
      (isCompact_univ_pi fun c => commonOrderCutHull_isCompact X A c)
  apply hc.image
  apply continuous_pi
  intro j
  exact continuous_finset_sum _ (fun c _ => ((continuous_apply c).comp continuous_fst).mul
    ((continuous_apply j).comp ((continuous_apply c).comp continuous_snd)))

#print axioms compact_orderInvariantK2_tables
end Compact
end SingleCopyGisin.TimeOrdered
