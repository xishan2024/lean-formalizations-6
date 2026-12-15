module

public import SingleCopyGisin

@[expose] public section

set_option linter.unusedSectionVars false
open scoped BigOperators
namespace SingleCopyGisin
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section Adaptive
variable {X A : ι → Type*} [∀ i, Fintype (A i)]

def cylinder (S : Finset ι) (a b : Config A) : Prop := restrict S a = restrict S b

noncomputable def prefixMass (p : Config X → Config A → ℝ)
    (S : Finset ι) (x : Config X) (b : Config A) : ℝ := by
  classical
  exact ∑ a : Config A, if cylinder S a b then p x a else 0

theorem prefixMass_settings (box : Box X A) (S : Finset ι) {x y : Config X}
    (hxy : restrict S x = restrict S y) (b : Config A) :
    prefixMass box.prob S x b = prefixMass box.prob S y b :=
  by
    classical
    unfold prefixMass
    have hc := box.noSignalling S x y (restrict S b) hxy
    convert hc using 1 <;> apply Finset.sum_congr rfl <;> intro a _ <;>
      by_cases ha : restrict S a = restrict S b <;> simp [cylinder, ha]

theorem cylinder_insert_iff {S : Finset ι} {i : ι} (hi : i ∉ S)
    (a b : Config A) (v : A i) :
    cylinder (insert i S) a (Function.update b i v) ↔ cylinder S a b ∧ a i = v := by
  have hpoint (T : Finset ι) (c d : Config A) :
      cylinder T c d ↔ ∀ j ∈ T, c j = d j := by
    constructor
    · intro h j hj
      exact congrFun h ⟨j, hj⟩
    · intro h
      funext j
      exact h j j.property
  rw [hpoint, hpoint]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro j hj
      have hji : j ≠ i := fun e => hi (e ▸ hj)
      simpa [Function.update_of_ne hji] using h j (Finset.mem_insert_of_mem hj)
    · simpa using h i (Finset.mem_insert_self i S)
  · rintro ⟨h, hv⟩ j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · simpa using hv
    · have hji : j ≠ i := fun e => hi (e ▸ hj)
      simpa [Function.update_of_ne hji] using h j hj

theorem sum_child_fibers (p : Config X → Config A → ℝ) {S : Finset ι}
    {i : ι} (hi : i ∉ S) (x : Config X) (b : Config A) :
    (∑ v : A i, prefixMass p (insert i S) x (Function.update b i v)) =
      prefixMass p S x b := by
  classical
  unfold prefixMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp only [cylinder_insert_iff hi]
  by_cases h : cylinder S a b
  · simp [h]
  · simp [h]

/-- Settings may depend on earlier outcomes, but each party is measured at
most once. An actual complete discrimination tree takes a leaf only at univ. -/
inductive AdaptiveTree (X A : ι → Type*) : Finset ι → Type _ where
  | leaf (S : Finset ι) : AdaptiveTree X A S
  | branch {S : Finset ι} (i : ι) (fresh : i ∉ S) (setting : X i)
      (next : A i → AdaptiveTree X A (insert i S)) : AdaptiveTree X A S

noncomputable def AdaptiveTree.leafMass (box : Box X A) :
    {S : Finset ι} → AdaptiveTree X A S → Config X → Config A → ℝ
  | S, .leaf _, x, b => prefixMass box.prob S x b
  | _, .branch i _ setting next, x, b =>
    ∑ v : A i, (next v).leafMass box (Function.update x i setting) (Function.update b i v)

theorem AdaptiveTree.leafMass_eq (box : Box X A) {S : Finset ι}
    (t : AdaptiveTree X A S) (x : Config X) (b : Config A) :
    t.leafMass box x b = prefixMass box.prob S x b := by
  classical
  induction t generalizing x b with
  | leaf S => rfl
  | @branch S i hi setting next ih =>
    simp only [leafMass, ih]
    rw [sum_child_fibers box.prob hi]
    apply prefixMass_settings box
    funext j
    have hji : (j : ι) ≠ i := fun e => hi (e ▸ j.property)
    exact Function.update_of_ne hji _ _

theorem AdaptiveTree.normalization (box : Box X A)
    (t : AdaptiveTree X A ∅) (x : Config X) (b : Config A) :
    t.leafMass box x b = 1 := by
  classical
  rw [leafMass_eq]
  have he (a : Config A) : cylinder ∅ a b := by
    funext j
    exact (Finset.notMem_empty _ j.property).elim
  simpa [prefixMass, he] using box.total x

theorem prefixMass_univ (box : Box X A) (x : Config X) (b : Config A) :
    prefixMass box.prob Finset.univ x b = box.prob x b := by
  classical
  have h (a : Config A) : cylinder Finset.univ a b ↔ a = b := by
    constructor
    · intro he
      funext i
      exact congrFun he ⟨i, Finset.mem_univ i⟩
    · intro he
      exact congrArg (restrict Finset.univ) he
  simp [prefixMass, h]

#print axioms sum_child_fibers
#print axioms AdaptiveTree.normalization

/-- Weight of one of the two discrimination labels in the same adaptive tree. -/
noncomputable def AdaptiveTree.labelMass (box : Box X A)
    (tag : Config X → Config A → Bool) (v : Bool) :
    {S : Finset ι} → AdaptiveTree X A S → Config X → Config A → ℝ
  | S, .leaf _, x, b => if tag x b = v then prefixMass box.prob S x b else 0
  | _, .branch i _ setting next, x, b =>
    ∑ a : A i, (next a).labelMass box tag v (Function.update x i setting) (Function.update b i a)

theorem prefixMass_nonneg (box : Box X A) (S : Finset ι) (x : Config X) (b : Config A) :
    0 ≤ prefixMass box.prob S x b := by
  classical
  unfold prefixMass
  apply Finset.sum_nonneg
  intro a _
  split
  · exact box.nonneg x a
  · exact le_rfl

theorem AdaptiveTree.labelMass_nonneg (box : Box X A)
    (tag : Config X → Config A → Bool) (v : Bool) {S : Finset ι}
    (t : AdaptiveTree X A S) (x : Config X) (b : Config A) :
    0 ≤ t.labelMass box tag v x b := by
  classical
  induction t generalizing x b with
  | leaf S =>
    simp only [labelMass]
    split
    · exact prefixMass_nonneg box S x b
    · exact le_rfl
  | branch i hi setting next ih =>
    exact Finset.sum_nonneg (fun a _ => ih a _ _)

theorem AdaptiveTree.labels_partition (box : Box X A)
    (tag : Config X → Config A → Bool) {S : Finset ι}
    (t : AdaptiveTree X A S) (x : Config X) (b : Config A) :
    t.labelMass box tag false x b + t.labelMass box tag true x b =
      t.leafMass box x b := by
  classical
  induction t generalizing x b with
  | leaf S => cases h : tag x b <;> simp [labelMass, leafMass, h]
  | branch i hi setting next ih =>
    simp only [labelMass, leafMass, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun a _ => ih a _ _)

theorem AdaptiveTree.labelMass_le_one (box : Box X A)
    (tag : Config X → Config A → Bool) (t : AdaptiveTree X A ∅)
    (x : Config X) (b : Config A) :
    t.labelMass box tag false x b ≤ 1 := by
  have hs := t.labels_partition box tag x b
  rw [t.normalization box x b] at hs
  linarith [t.labelMass_nonneg box tag true x b]


/-- The nonsignalling side of the overlap estimate in Eq. (3).
The two remaining bounds supplied by the Born table are explicit premises. -/
theorem AdaptiveTree.overlap_le_born {L : Type*} [Fintype L]
    (E F : L → Prop) [DecidablePred E] [DecidablePred F]
    (w : L → ℝ) (hw : ∀ k, 0 ≤ w k) (boxes : L → Box X A)
    (tag : Config X → Config A → Bool) (t : AdaptiveTree X A ∅)
    (x : Config X) (b : Config A) (qBound : ℝ)
    (hE : (∑ k : L, if E k then w k * t.labelMass (boxes k) tag false x b else 0) ≤ 0)
    (hF : (∑ k : L, if F k then w k * t.labelMass (boxes k) tag true x b else 0) ≤ qBound) :
    (∑ k : L, if E k ∧ F k then w k else 0) ≤ qBound := by
  let q k := t.labelMass (boxes k) tag false x b
  have hq (k : L) : 0 ≤ q k := t.labelMass_nonneg (boxes k) tag false x b
  have h1 (k : L) : q k ≤ 1 := t.labelMass_le_one (boxes k) tag x b
  have hc (k : L) : 1 - q k = t.labelMass (boxes k) tag true x b := by
    have ht := t.labels_partition (boxes k) tag x b
    rw [t.normalization (boxes k) x b] at ht
    dsimp [q]
    linarith
  have h := overlap_le_cross_mass E F w q hw hq h1
  simp only [hc, Finset.sum_add_distrib] at h
  exact h.trans (by simpa using add_le_add hE hF)

#print axioms AdaptiveTree.labels_partition
#print axioms AdaptiveTree.overlap_le_born

end Adaptive


section QuantumOverlap
variable {Z L : Type*} [Fintype Z] [Fintype L]

noncomputable def leafAmplitude (M : L → Z → ℂ) (s : Z → ℂ) (l : L) : ℂ :=
  ∑ z, M l z * s z

theorem leafAmplitude_add (M : L → Z → ℂ) (s u : Z → ℂ) (l : L) :
    leafAmplitude M (fun z => s z + u z) l =
      leafAmplitude M s l + leafAmplitude M u l := by
  simp [leafAmplitude, mul_add, Finset.sum_add_distrib]

theorem leafAmplitude_smul (M : L → Z → ℂ) (s : Z → ℂ) (c : ℂ) (l : L) :
    leafAmplitude M (fun z => c * s z) l = c * leafAmplitude M s l := by
  simp only [leafAmplitude, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  ring

/-- The two crossed Born sums for a tree separating s from the orthogonal
remainder u. The labels and vectors refer to the same tree. -/
theorem quantumCrossedBorn (M : L → Z → ℂ) (s u : Z → ℂ) (c : ℂ) (tag : L → Bool)
    (hs : ∀ l, tag l = true → leafAmplitude M s l = 0)
    (hu : ∀ l, tag l = false → leafAmplitude M u l = 0)
    (mass : (∑ l, ‖leafAmplitude M s l‖ ^ 2) = ∑ z, ‖s z‖ ^ 2) :
    (∑ l, if tag l then ‖leafAmplitude M s l‖ ^ 2 else 0) = 0 ∧
    (∑ l, if tag l then 0 else ‖leafAmplitude M (fun z => c * s z + u z) l‖ ^ 2) =
      ‖c‖ ^ 2 * ∑ z, ‖s z‖ ^ 2 := by
  classical
  constructor
  · apply Finset.sum_eq_zero
    intro l _
    cases h : tag l <;> simp [h, hs]
  · rw [← mass, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    cases h : tag l
    · simp [h, leafAmplitude_add, leafAmplitude_smul, hu l h, norm_mul, mul_pow]
    · simp [h, hs l h]

end QuantumOverlap

#print axioms quantumCrossedBorn



section LeafParseval
variable {Z L : Type*} [Fintype Z] [Fintype L] [DecidableEq Z]

theorem leafAmplitude_inner (M : L → Z → ℂ) (s u : Z → ℂ)
    (hM : ∀ z w, (∑ l, (star (M l z)) * M l w) = if z = w then 1 else 0) :
    (∑ l, star (leafAmplitude M s l) * leafAmplitude M u l) =
      ∑ z, star (s z) * u z := by
  classical
  calc
    _ = ∑ l : L, ∑ z : Z, ∑ w : Z, (star (s z) * u w) * (star (M l z) * M l w) := by
      apply Finset.sum_congr rfl
      intro l _
      simp only [leafAmplitude, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro z _
      apply Finset.sum_congr rfl
      intro w _
      ring
    _ = ∑ z : Z, ∑ w : Z, (star (s z) * u w) * ∑ l : L, star (M l z) * M l w := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro z _
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro z _
      simp only [hM, mul_ite, mul_one, mul_zero]
      simp

theorem leafAmplitude_parseval (M : L → Z → ℂ) (s : Z → ℂ)
    (hM : ∀ z w, (∑ l, (star (M l z)) * M l w) = if z = w then 1 else 0) :
    (∑ l, ‖leafAmplitude M s l‖ ^ 2) = ∑ z, ‖s z‖ ^ 2 := by
  have h := leafAmplitude_inner M s s hM
  have hnorm (z : ℂ) : star z * z = (↑(‖z‖ ^ 2) : ℂ) := by
    rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
    rfl
  simp only [hnorm, ← Complex.ofReal_sum] at h
  exact Complex.ofReal_injective h

end LeafParseval
#print axioms leafAmplitude_parseval



section BranchParseval

variable {A B Z L : Type*} [Fintype A] [Fintype B] [Fintype Z] [Fintype L]
variable [DecidableEq B] [DecidableEq Z]

/-- Composing a local basis with a different complete measurement in each
branch still gives a complete measurement of the original tensor product. -/
theorem branchMeasurement_complete (M : A → B → ℂ) (N : A → L → Z → ℂ)
    (hM : ∀ b c, (∑ a, star (M a b) * M a c) = if b = c then 1 else 0)
    (hN : ∀ a z w, (∑ l, star (N a l z) * N a l w) = if z = w then 1 else 0)
    (p q : B × Z) :
    (∑ k : A × L, star (M k.1 p.1 * N k.1 k.2 p.2) *
      (M k.1 q.1 * N k.1 k.2 q.2)) = if p = q then 1 else 0 := by
  classical
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ a : A, (star (M a p.1) * M a q.1) * ∑ l : L, star (N a l p.2) * N a l q.2 := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      rw [star_mul]
      ring
    _ = ((∑ a : A, star (M a p.1) * M a q.1) : ℂ) *
      (if p.2 = q.2 then 1 else 0) := by simp only [hN, Finset.sum_mul]
    _ = _ := by
      rw [hM]
      rcases p with ⟨p₁,p₂⟩
      rcases q with ⟨q₁,q₂⟩
      by_cases h₁ : p₁ = q₁ <;> by_cases h₂ : p₂ = q₂ <;> simp [h₁,h₂]

end BranchParseval

theorem Basis.row_inner {k : ℕ} (U : Basis k) (b c : Fin k) :
    (∑ a, star (star (U.coef b a)) * star (U.coef c a)) = if b = c then 1 else 0 := by
  classical
  let M : Matrix (Fin k) (Fin k) ℂ := U.coef
  have h : M.conjTranspose * M = 1 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.one_apply]
    simp only [Matrix.conjTranspose_apply]
    exact U.inner i j
  have h' := mul_eq_one_comm.mp h
  have hb := congrArg (fun W : Matrix (Fin k) (Fin k) ℂ => W b c) h'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hb
  simp only [star_star]
  exact hb

#print axioms branchMeasurement_complete
#print axioms Basis.row_inner
def LocalWord : List ℕ → Type
  | [] => Unit
  | k :: ks => Fin k × LocalWord ks

instance localWordFintype (ks : List ℕ) : Fintype (LocalWord ks) := by
  induction ks with
  | nil => exact inferInstanceAs (Fintype Unit)
  | cons k ks ih =>
    letI := ih
    exact inferInstanceAs (Fintype (Fin k × LocalWord ks))

instance localWordDecEq (ks : List ℕ) : DecidableEq (LocalWord ks) := by
  induction ks with
  | nil => exact inferInstanceAs (DecidableEq Unit)
  | cons k ks ih =>
    letI := ih
    exact inferInstanceAs (DecidableEq (Fin k × LocalWord ks))

/-- Each party is measured once, with a basis selected from earlier outcomes. -/
inductive LocalProjectiveTree : List ℕ → Type
  | leaf : LocalProjectiveTree []
  | branch {k ks} (U : Basis k) (next : Fin k → LocalProjectiveTree ks) :
      LocalProjectiveTree (k :: ks)

noncomputable def LocalProjectiveTree.coeff {ks : List ℕ} (T : LocalProjectiveTree ks) :
    LocalWord ks → LocalWord ks → ℂ :=
  match T with
  | .leaf => fun _ _ => 1
  | .branch U next => fun a z => star (U.coef z.1 a.1) * (next a.1).coeff a.2 z.2

theorem LocalProjectiveTree.complete {ks : List ℕ} (T : LocalProjectiveTree ks)
    (z w : LocalWord ks) :
    (∑ a, star (T.coeff a z) * T.coeff a w) = if z = w then 1 else 0 := by
  induction T with
  | leaf =>
    change (∑ a : Unit, star (1 : ℂ) * 1) = if z = w then 1 else 0
    have : z = w := Subsingleton.elim (α := Unit) z w
    simp [this]
  | @branch k ks U next ih =>
    exact branchMeasurement_complete (fun a b => star (U.coef b a))
      (fun a => (next a).coeff) U.row_inner ih z w

theorem LocalProjectiveTree.parseval {ks : List ℕ} (T : LocalProjectiveTree ks)
    (s : LocalWord ks → ℂ) :
    (∑ l, ‖leafAmplitude T.coeff s l‖ ^ 2) = ∑ z, ‖s z‖ ^ 2 :=
  leafAmplitude_parseval T.coeff s T.complete

theorem LocalProjectiveTree.crossedBorn {ks : List ℕ} (T : LocalProjectiveTree ks)
    (s u : LocalWord ks → ℂ) (c : ℂ) (tag : LocalWord ks → Bool)
    (hs : ∀ l, tag l = true → leafAmplitude T.coeff s l = 0)
    (hu : ∀ l, tag l = false → leafAmplitude T.coeff u l = 0) :
    (∑ l, if tag l then ‖leafAmplitude T.coeff s l‖ ^ 2 else 0) = 0 ∧
    (∑ l, if tag l then 0 else ‖leafAmplitude T.coeff (fun z => c * s z + u z) l‖ ^ 2) =
      ‖c‖ ^ 2 * ∑ z, ‖s z‖ ^ 2 :=
  quantumCrossedBorn T.coeff s u c tag hs hu (T.parseval s)

#print axioms LocalProjectiveTree.complete
#print axioms LocalProjectiveTree.crossedBorn
noncomputable def localCondition {k : ℕ} {ks : List ℕ} (U : Basis k)
    (s : LocalWord (k :: ks) → ℂ) (a : Fin k) (z : LocalWord ks) : ℂ :=
  ∑ b : Fin k, star (U.coef b a) * s (b,z)

theorem LocalProjectiveTree.branch_amplitude {k : ℕ} {ks : List ℕ}
    (U : Basis k) (T : Fin k → LocalProjectiveTree ks)
    (s : LocalWord (k :: ks) → ℂ) (a : Fin k) (l : LocalWord ks) :
    leafAmplitude (.branch U T : LocalProjectiveTree (k :: ks)).coeff s (a,l) =
      leafAmplitude (T a).coeff (localCondition U s a) l := by
  unfold leafAmplitude localCondition
  change (∑ p : Fin k × LocalWord ks,
    (star (U.coef p.1 a) * (T a).coeff l p.2) * s p) = _
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

def LeafSeparation {ks : List ℕ} (T : LocalProjectiveTree ks)
    (s u : LocalWord ks → ℂ) (tag : LocalWord ks → Bool) : Prop :=
  (∀ l, tag l = true → leafAmplitude T.coeff s l = 0) ∧
  (∀ l, tag l = false → leafAmplitude T.coeff u l = 0)

/-- The linear-algebra input at a single party: preserve orthogonality in every
conditional branch by a basis choice. -/
def LocalOrthogonalitySplit : Prop :=
  ∀ (k : ℕ) (ks : List ℕ) (s u : LocalWord (k :: ks) → ℂ),
    (∑ z, star (s z) * u z) = 0 →
    ∃ U : Basis k, ∀ a, (∑ z, star (localCondition U s a z) * localCondition U u a z) = 0

theorem separationTree_of_localSplit (split : LocalOrthogonalitySplit)
    (ks : List ℕ) (s u : LocalWord ks → ℂ)
    (orth : (∑ z, star (s z) * u z) = 0) :
    ∃ (T : LocalProjectiveTree ks) (tag : LocalWord ks → Bool), LeafSeparation T s u tag := by
  induction ks with
  | nil =>
    change (∑ z : Unit, star (s z) * u z) = 0 at orth
    have h : star (s ()) * u () = 0 := by simpa only [Fintype.sum_unique] using orth
    rcases mul_eq_zero.mp h with hs | hu
    · have hs' : s () = 0 := by simpa using congrArg star hs
      refine ⟨.leaf, fun _ => true, ?_⟩
      constructor
      · intro l hl
        change (∑ z : Unit, (1 : ℂ) * s z) = 0
        simp [hs']
      · intro l hl
        cases hl
    · refine ⟨.leaf, fun _ => false, ?_⟩
      constructor
      · intro l hl
        cases hl
      · intro l hl
        change (∑ z : Unit, (1 : ℂ) * u z) = 0
        simp [hu]
  | cons k ks ih =>
    obtain ⟨U, hu⟩ := split k ks s u orth
    choose T tag h using fun a => ih (localCondition U s a) (localCondition U u a) (hu a)
    refine ⟨.branch U T, fun l => tag l.1 l.2, ?_, ?_⟩
    · rintro ⟨a,l⟩ hl
      rw [LocalProjectiveTree.branch_amplitude]
      exact (h a).1 l hl
    · rintro ⟨a,l⟩ hl
      rw [LocalProjectiveTree.branch_amplitude]
      exact (h a).2 l hl

#print axioms separationTree_of_localSplit



section PairBalance

theorem unitPhase_real (z : ℂ) : ∃ u : ℂ, ‖u‖ = 1 ∧ (u * z).im = 0 := by
  by_cases hz : z = 0
  · exact ⟨1, by simp, by simp [hz]⟩
  · let u := star z / (↑‖z‖ : ℂ)
    have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    refine ⟨u, ?_, ?_⟩
    · simp [u, norm_div, hn, Complex.star_def]
    · have he : u * z = (↑(Complex.normSq z / ‖z‖) : ℂ) := by
        dsimp [u]
        rw [div_mul_eq_mul_div, Complex.ofReal_div, Complex.normSq_eq_conj_mul_self]
      rw [he, Complex.ofReal_im]

theorem pair_phase_on_diagonal_line (v b c : ℂ) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ (star v * (u*b + star u*c)).im = 0 := by
  obtain ⟨u, hn, hu⟩ := unitPhase_real (star v * b - v * star c)
  refine ⟨u, hn, ?_⟩
  convert hu using 1 <;>
    simp only [Complex.star_def, Complex.mul_im, Complex.mul_re, Complex.sub_im,
      Complex.sub_re, Complex.add_im, Complex.add_re, Complex.conj_re, Complex.conj_im] <;>
    ring

end PairBalance
#print axioms pair_phase_on_diagonal_line
section PairAverage
theorem complex_line_of_im_zero {v w : ℂ} (hv : v ≠ 0)
    (hi : (star v * w).im = 0) : ∃ r : ℝ, w = (r : ℂ) * v := by
  let p := star v * w
  let a := Complex.normSq v
  have ha : a ≠ 0 := by simp [a, Complex.normSq_eq_zero, hv]
  have hr : ((p.re : ℝ) : ℂ) = p := by
    apply Complex.ext
    · exact Complex.ofReal_re _
    · exact hi.symm
  have hnorm : star v * v = (a : ℂ) := Complex.normSq_eq_conj_mul_self.symm
  refine ⟨p.re / a, ?_⟩
  apply mul_left_cancel₀ (a := star v) (by simpa using hv)
  change p = star v * (((p.re / a : ℝ) : ℂ) * v)
  calc
    p = (p.re : ℂ) := hr.symm
    _ = (↑((p.re / a) * a) : ℂ) := by rw [div_mul_cancel₀ _ ha]
    _ = _ := by rw [Complex.ofReal_mul, ← hnorm]; ring

theorem real_pair_average (r : ℝ) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, t + r * (Real.sqrt (1 - t) * Real.sqrt t) = 1/2 := by
  let f : ℝ → ℝ := fun t => t + r * (Real.sqrt (1-t) * Real.sqrt t)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hf0 : f 0 = 0 := by simp [f]
  have hf1 : f 1 = 1 := by simp [f]
  have hv : (1/2 : ℝ) ∈ Set.Icc (f 0) (f 1) := by rw [hf0,hf1]; constructor <;> norm_num
  exact intermediate_value_Icc zero_le_one hf.continuousOn hv

theorem complex_pair_average (a b c d : ℂ) :
    ∃ (u : ℂ) (t : ℝ), ‖u‖ = 1 ∧ t ∈ Set.Icc (0 : ℝ) 1 ∧
      a + (t : ℂ) * (d-a) +
        (↑(Real.sqrt (1-t) * Real.sqrt t) : ℂ) * (u*b + star u*c) = (a+d)/2 := by
  by_cases h : d = a
  · use 1, 0
    simp [h]
  · have hv : d-a ≠ 0 := sub_ne_zero.mpr h
    obtain ⟨u, hu, hu'⟩ := pair_phase_on_diagonal_line (d-a) b c
    obtain ⟨r, hr⟩ := complex_line_of_im_zero hv hu'
    obtain ⟨t, ht, ht'⟩ := real_pair_average r
    refine ⟨u,t,hu,ht,?_⟩
    have he : (t : ℂ) + (r : ℂ) * (↑(Real.sqrt (1-t) * Real.sqrt t) : ℂ) = 1/2 := by
      have hc := congrArg Complex.ofReal ht'
      push_cast at hc
      simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_one] using hc
    rw [hr]
    calc
      _ = a + ((t : ℂ) + (r : ℂ) * (↑(Real.sqrt (1-t) * Real.sqrt t) : ℂ)) * (d-a) := by ring
      _ = _ := by rw [he]; ring

end PairAverage
#print axioms complex_pair_average
theorem average_sq_norm_lt (a b : ℂ) (hne : a ≠ b) :
    ‖(a+b)/2‖ ^ 2 + ‖(a+b)/2‖ ^ 2 < ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  have h₀ : 0 < Complex.normSq (a-b) := by
    exact lt_of_le_of_ne (Complex.normSq_nonneg _) (Ne.symm
      (mt Complex.normSq_eq_zero.mp (sub_ne_zero.mpr hne)))
  have hd : (a+b)/2 = ((1/2 : ℝ) : ℂ) * (a+b) := by
    push_cast
    ring
  rw [hd]
  simp only [Complex.sq_norm, Complex.normSq_mul, Complex.normSq_ofReal] at *
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im] at h₀ ⊢
  nlinarith

theorem all_diagonals_equal_of_minimum {I : Type*} [Fintype I] [DecidableEq I]
    (S : Set (I → ℂ)) (x : I → ℂ)
    (hmin : ∀ y ∈ S, (∑ i, ‖x i‖ ^ 2) ≤ ∑ i, ‖y i‖ ^ 2)
    (hbalance : ∀ i j, i ≠ j → ∃ y ∈ S,
      y i = (x i+x j)/2 ∧ y j = (x i+x j)/2 ∧ ∀ l, l ≠ i → l ≠ j → y l = x l) :
    ∀ i j, x i = x j := by
  intro i j
  by_contra hne
  have hij : i ≠ j := fun e => hne (congrArg x e)
  obtain ⟨y,hy, hyi,hyj,hyrest⟩ := hbalance i j hij
  have hdiff :
      (∑ l : I, (‖y l‖ ^ 2 - ‖x l‖ ^ 2)) =
      (‖y i‖ ^ 2 - ‖x i‖ ^ 2) + (‖y j‖ ^ 2 - ‖x j‖ ^ 2) := by
    have hs : ({i,j} : Finset I) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hs]
    · simp [hij] <;> ring
    · intro l _ hl
      have hli : l ≠ i := fun h => hl (by simp [h])
      have hlj : l ≠ j := fun h => hl (by simp [h])
      simp [hyrest l hli hlj]
  rw [Finset.sum_sub_distrib, hyi, hyj] at hdiff
  linarith [hmin y hy, average_sq_norm_lt _ _ hne]

#print axioms all_diagonals_equal_of_minimum
section CompactBasis
open Set

def BasisMatrices (k : ℕ) : Set (Fin k → Fin k → ℂ) :=
  {U | ∀ a b, (∑ z, star (U z a) * U z b) = if a = b then 1 else 0}

theorem basisMatrices_compact (k : ℕ) : IsCompact (BasisMatrices k) := by
  classical
  have he (a b : Fin k) : Continuous (fun U : Fin k → Fin k → ℂ =>
      ∑ z, star (U z a) * U z b) := by fun_prop
  have hclosed : IsClosed (BasisMatrices k) := by
    have heq : BasisMatrices k = ⋂ a : Fin k, ⋂ b : Fin k,
        {U | (∑ z, star (U z a) * U z b) = if a = b then 1 else 0} := by
      ext U
      simp [BasisMatrices]
    rw [heq]
    exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_eq (he a b) continuous_const
  have hball : IsCompact
      (Set.pi Set.univ (fun _ : Fin k =>
        Set.pi Set.univ (fun _ : Fin k => Metric.closedBall (0 : ℂ) 1))) := by
    have h : IsCompact {U : Fin k → Fin k → ℂ | ∀ z a, U z a ∈ Metric.closedBall (0 : ℂ) 1} :=
      isCompact_pi_infinite fun z : Fin k =>
        isCompact_pi_infinite fun a : Fin k => isCompact_closedBall (0 : ℂ) 1
    convert h using 1
    ext U
    simp
  refine hball.of_isClosed_subset hclosed ?_
  intro U hU
  simp only [Set.mem_pi, Set.mem_univ, Metric.mem_closedBall, dist_zero_right, forall_true_left]
  intro z a
  have hu : (∑ w, star (U w a) * U w a) = 1 := by simpa using hU a a
  have hhC : ((↑(∑ w, Complex.normSq (U w a)) : ℂ)) = 1 := by
    rw [Complex.ofReal_sum]
    simpa only [Complex.normSq_eq_conj_mul_self, ← Complex.star_def] using hu
  have hh : (∑ w, Complex.normSq (U w a)) = 1 :=
    Complex.ofReal_injective (by simpa only [Complex.ofReal_one] using hhC)
  have hm : Complex.normSq (U z a) ≤ 1 := by
    rw [← hh]
    exact Finset.single_le_sum (fun w _ => Complex.normSq_nonneg (U w a)) (Finset.mem_univ z)
  rw [← Complex.sq_norm] at hm
  nlinarith [norm_nonneg (U z a)]

theorem basisMatrices_nonempty (k : ℕ) : (BasisMatrices k).Nonempty := by
  classical
  refine ⟨fun z a => if z = a then 1 else 0, ?_⟩
  intro a b
  by_cases h : a = b
  · subst b
    simp
  · have hz (z : Fin k) :
        star (if z = a then (1 : ℂ) else 0) * (if z = b then 1 else 0) = 0 := by
      by_cases ha : z = a
      · subst z
        simp [h]
      · simp [ha]
    simp [hz,h,Ne.symm h]

noncomputable def diagonalIn {k : ℕ} (A U : Fin k → Fin k → ℂ) (i : Fin k) : ℂ :=
  ∑ z, ∑ w, star (U z i) * A z w * U w i

theorem exists_minimum_diagonal_basis {k : ℕ} (A : Fin k → Fin k → ℂ) :
    ∃ U ∈ BasisMatrices k, ∀ V ∈ BasisMatrices k,
      (∑ i, ‖diagonalIn A U i‖ ^ 2) ≤ ∑ i, ‖diagonalIn A V i‖ ^ 2 := by
  have hc : Continuous (fun U : Fin k → Fin k → ℂ => ∑ i, ‖diagonalIn A U i‖ ^ 2) := by
    unfold diagonalIn
    fun_prop
  obtain ⟨U, hU, hm⟩ := (basisMatrices_compact k).exists_isMinOn (basisMatrices_nonempty k) hc.continuousOn
  exact ⟨U,hU,hm⟩
end CompactBasis

#print axioms exists_minimum_diagonal_basis



section RotateColumns

variable {k : ℕ}
abbrev CVector := Fin k → ℂ

noncomputable def vecPair (p q : ℂ) (u v : CVector (k := k)) : CVector (k := k) :=
  fun z => p * u z + q * v z

noncomputable def colGram (u v : CVector (k := k)) : ℂ :=
  ∑ z, star (u z) * v z

theorem colGram_left (p q : ℂ) (u v w : CVector (k := k)) :
    colGram (vecPair p q u v) w = star p * colGram u w + star q * colGram v w := by
  simp [colGram, vecPair, star_add, star_mul, add_mul, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]

theorem colGram_right (p q : ℂ) (u v w : CVector (k := k)) :
    colGram w (vecPair p q u v) = p * colGram w u + q * colGram w v := by
  simp [colGram, vecPair, mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum,
    mul_assoc, mul_left_comm, mul_comm]

noncomputable def mixColumns (U : Fin k → Fin k → ℂ) (i j : Fin k) (ζ : ℂ)
    (r s : ℝ) (z a : Fin k) : ℂ :=
  if a = i then vecPair (r : ℂ) (ζ * (s : ℂ)) (fun w => U w i) (fun w => U w j) z
  else if a = j then vecPair (-(s : ℂ)) (ζ * (r : ℂ)) (fun w => U w i) (fun w => U w j) z
  else U z a

theorem mixColumns_basis (U : Fin k → Fin k → ℂ) (hU : U ∈ BasisMatrices k)
    (i j : Fin k) (hij : i ≠ j) (ζ : ℂ) (hζ : ‖ζ‖ = 1) (r s : ℝ)
    (hrs : r * r + s * s = 1) : mixColumns U i j ζ r s ∈ BasisMatrices k := by
  have hG (a b : Fin k) : colGram (fun z => U z a) (fun z => U z b) =
      if a = b then 1 else 0 := hU a b
  have hζc : star ζ * ζ = 1 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, ← Complex.sq_norm, hζ]
    norm_num
  change (starRingEnd ℂ) ζ * ζ = 1 at hζc
  have hrsc : (r : ℂ) * r + (s : ℂ) * s = 1 := by exact_mod_cast hrs
  have sr : star (r : ℂ) = r := by simp [Complex.star_def]
  have ss : star (s : ℂ) = s := by simp [Complex.star_def]
  intro a b
  change colGram (fun z => mixColumns U i j ζ r s z a) (fun z => mixColumns U i j ζ r s z b) = _
  by_cases ai : a = i
  · subst a
    by_cases bi : b = i
    · subst b
      simp only [mixColumns, if_pos rfl, if_true, if_false, if_neg (Ne.symm hij)]
      rw [colGram_left, colGram_right, colGram_right]
      simp [hG,hij,Ne.symm hij,star_mul,sr,ss]
      linear_combination hrsc + ((s : ℂ)^2) * hζc
    · by_cases bj : b = j
      · subst b
        simp only [mixColumns, if_pos rfl, if_true, if_false, if_neg (Ne.symm hij)]
        rw [colGram_left, colGram_right, colGram_right]
        simp [hG,hij,Ne.symm hij,star_mul,sr,ss]
        linear_combination (r : ℂ) * (s : ℂ) * hζc
      · simp [mixColumns, bi, bj, Ne.symm bi, Ne.symm bj, colGram_left, hG]
  · by_cases aj : a = j
    · subst a
      by_cases bi : b = i
      · subst b
        simp only [mixColumns, if_pos rfl, if_true, if_false, if_neg (Ne.symm hij)]
        rw [colGram_left, colGram_right, colGram_right]
        simp [hG,hij,Ne.symm hij,star_mul,sr,ss]
        linear_combination (r : ℂ) * (s : ℂ) * hζc
      · by_cases bj : b = j
        · subst b
          simp only [mixColumns, if_pos rfl, if_true, if_false, if_neg (Ne.symm hij)]
          rw [colGram_left, colGram_right, colGram_right]
          simp [hG,hij,Ne.symm hij,star_mul,sr,ss]
          linear_combination hrsc + ((r : ℂ)^2) * hζc
        · simp [mixColumns, ai, bi, bj, Ne.symm bi, Ne.symm bj, colGram_left, hG]
    · by_cases bi : b = i
      · subst b
        simp [mixColumns, ai, aj, colGram_right, hG]
      · by_cases bj : b = j
        · subst b
          simp [mixColumns, ai, aj, Ne.symm hij, colGram_right, hG]
        · simp [mixColumns, ai,aj,bi,bj,hG]

end RotateColumns
#print axioms mixColumns_basis
theorem diagonal_basis_trace {k : ℕ} (A U : Fin k → Fin k → ℂ) (hU : U ∈ BasisMatrices k) :
    (∑ i, diagonalIn A U i) = ∑ i, A i i := by
  let B : Basis k := ⟨U, hU⟩
  have hr (z w : Fin k) : (∑ i, star (U z i) * U w i) = if z = w then 1 else 0 := by
    simpa only [star_star, mul_comm, eq_comm, B] using B.row_inner w z
  calc
    _ = ∑ z : Fin k, ∑ w : Fin k, A z w * ∑ i : Fin k, star (U z i) * U w i := by
      unfold diagonalIn
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro z _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro w _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      apply Finset.sum_congr rfl
      intro z _
      simp only [hr, mul_ite, mul_one, mul_zero]
      simp

theorem zero_of_constant_zero_sum {k : ℕ} (v : Fin k → ℂ)
    (hEq : ∀ i j, v i = v j) (hTrace : ∑ i, v i = 0) (j : Fin k) :
    v j = 0 := by
  have hk : (k : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.zero_lt_of_lt j.isLt)
  have hv : (k : ℂ) * v j = 0 := by
    simp_rw [fun i : Fin k => hEq i j] at hTrace
    simpa [nsmul_eq_mul] using hTrace
  exact (mul_eq_zero.mp hv).resolve_left hk

#print axioms diagonal_basis_trace
#print axioms zero_of_constant_zero_sum
section MatrixForm
variable {k : ℕ}

noncomputable def matrixAction (A : Fin k → Fin k → ℂ) (x : CVector (k := k)) : CVector (k := k) :=
  fun z => ∑ w, A z w * x w

theorem matrixAction_vecPair (A : Fin k → Fin k → ℂ) (p q : ℂ) (u v : CVector (k := k)) :
    matrixAction A (vecPair p q u v) = vecPair p q (matrixAction A u) (matrixAction A v) := by
  funext z
  simp [matrixAction, vecPair, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]

noncomputable def matrixForm (A : Fin k → Fin k → ℂ) (u v : CVector (k := k)) : ℂ :=
  colGram u (matrixAction A v)

theorem matrixForm_linear_left (A : Fin k → Fin k → ℂ) (p q : ℂ) (u v w : CVector (k := k)) :
    matrixForm A (vecPair p q u v) w = star p * matrixForm A u w + star q * matrixForm A v w :=
  colGram_left p q u v (matrixAction A w)

theorem matrixForm_linear_right (A : Fin k → Fin k → ℂ) (p q : ℂ) (u v w : CVector (k := k)) :
    matrixForm A w (vecPair p q u v) = p * matrixForm A w u + q * matrixForm A w v := by
  unfold matrixForm
  rw [matrixAction_vecPair, colGram_right]

theorem diagonalIn_eq_form (A U : Fin k → Fin k → ℂ) (i : Fin k) :
    diagonalIn A U i = matrixForm A (fun z => U z i) (fun z => U z i) := by
  simp only [diagonalIn,matrixForm,colGram,matrixAction,Finset.mul_sum,mul_assoc]

theorem matrixForm_real_mix (A : Fin k → Fin k → ℂ) (u v : CVector (k := k))
    (ζ : ℂ) (hζ : ‖ζ‖ = 1) (r s : ℝ) :
    let w := vecPair (r : ℂ) (ζ * ↑s) u v
    matrixForm A w w = (r : ℂ)^2 * matrixForm A u u +
      ((r : ℂ)*(s : ℂ)) * (ζ * matrixForm A u v + star ζ * matrixForm A v u) +
      (s : ℂ)^2 * matrixForm A v v := by
  dsimp only
  rw [matrixForm_linear_left, matrixForm_linear_right, matrixForm_linear_right]
  have hζc : star ζ * ζ = 1 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, ← Complex.sq_norm, hζ]
    norm_num
  have sr : star (r : ℂ) = r := by simp [Complex.star_def]
  have ss : star (s : ℂ) = s := by simp [Complex.star_def]
  rw [star_mul, sr, ss]
  linear_combination ((s : ℂ)^2 * matrixForm A v v) * hζc

end MatrixForm
#print axioms matrixForm_real_mix
theorem balance_basis_two_diagonals {k : ℕ} (A U : Fin k → Fin k → ℂ) (hU : U ∈ BasisMatrices k)
    (i j : Fin k) (hij : i ≠ j) :
    ∃ V ∈ BasisMatrices k,
      diagonalIn A V i = (diagonalIn A U i + diagonalIn A U j)/2 ∧
      diagonalIn A V j = (diagonalIn A U i + diagonalIn A U j)/2 ∧
      ∀ l, l ≠ i → l ≠ j → diagonalIn A V l = diagonalIn A U l := by
  let u : CVector (k := k) := fun z => U z i
  let v : CVector (k := k) := fun z => U z j
  obtain ⟨ζ,t,hζ,ht,havg⟩ := complex_pair_average
    (matrixForm A u u) (matrixForm A u v) (matrixForm A v u) (matrixForm A v v)
  let r := Real.sqrt (1-t)
  let s := Real.sqrt t
  have hrr : r^2 = 1-t := Real.sq_sqrt (sub_nonneg.mpr ht.2)
  have hss : s^2 = t := Real.sq_sqrt ht.1
  have huv : r*r+s*s=1 := by nlinarith only [hrr,hss]
  let V := mixColumns U i j ζ r s
  have hV : V ∈ BasisMatrices k := mixColumns_basis U hU i j hij ζ hζ r s huv
  have hkeep (l : Fin k) (hli : l ≠ i) (hlj : l ≠ j) :
      diagonalIn A V l = diagonalIn A U l := by
    simp [V,mixColumns,hli,hlj,diagonalIn]
  have hi : diagonalIn A V i = (diagonalIn A U i + diagonalIn A U j)/2 := by
    have hcol : (fun z => V z i) = vecPair (r : ℂ) (ζ * ↑s) u v := by
      funext z
      simp [V,mixColumns,u,v]
    rw [diagonalIn_eq_form, hcol, matrixForm_real_mix A u v ζ hζ r s,
      diagonalIn_eq_form A U i, diagonalIn_eq_form A U j]
    have hrC : (r : ℂ)^2 = (↑(1-t : ℝ) : ℂ) := by exact_mod_cast hrr
    have hsC : (s : ℂ)^2 = (t : ℂ) := by exact_mod_cast hss
    rw [hrC, hsC]
    change _ = (matrixForm A u u + matrixForm A v v)/2
    have hcast : (r : ℂ) * (s : ℂ) = (↑(Real.sqrt (1-t) * Real.sqrt t) : ℂ) := by
      rw [Complex.ofReal_mul]
    rw [hcast]
    rw [← havg]
    push_cast
    ring
  have hj : diagonalIn A V j = (diagonalIn A U i + diagonalIn A U j)/2 := by
    have hsum : (∑ l, (diagonalIn A V l - diagonalIn A U l)) = 0 := by
      rw [Finset.sum_sub_distrib, diagonal_basis_trace A V hV, diagonal_basis_trace A U hU, sub_self]
    have hsmall : ({i,j} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsmall] at hsum
    · simp [hij] at hsum
      linear_combination hsum - hi
    · intro l _ hl
      have hli : l ≠ i := fun h => hl (by simp [h])
      have hlj : l ≠ j := fun h => hl (by simp [h])
      rw [hkeep l hli hlj, sub_self]
  exact ⟨V,hV,hi,hj,hkeep⟩

#print axioms balance_basis_two_diagonals
theorem exists_zero_diagonal_basis {k : ℕ} (A : Fin k → Fin k → ℂ) (hr : (∑ i, A i i) = 0) :
    ∃ U : Basis k, ∀ i, diagonalIn A U.coef i = 0 := by
  let S : Set (Fin k → ℂ) := {x | ∃ U ∈ BasisMatrices k, ∀ i, x i = diagonalIn A U i}
  obtain ⟨U,hU,hMin⟩ := exists_minimum_diagonal_basis A
  let x := diagonalIn A U
  have hh : ∀ y ∈ S, (∑ i, ‖x i‖^2) ≤ ∑ i, ‖y i‖^2 := by
    rintro y ⟨V,hV,hEq⟩
    simp_rw [hEq]
    exact hMin V hV
  have heq : ∀ i j, x i = x j := by
    apply all_diagonals_equal_of_minimum S x hh
    intro i j hij
    obtain ⟨V,hV,h₁,h₂,hkeep⟩ := balance_basis_two_diagonals A U hU i j hij
    exact ⟨diagonalIn A V, ⟨V,hV,fun _ => rfl⟩, h₁,h₂,hkeep⟩
  refine ⟨⟨U,hU⟩, ?_⟩
  apply zero_of_constant_zero_sum x heq
  exact (diagonal_basis_trace A U hU).trans hr

noncomputable def conditionalMatrix {k : ℕ} {ks : List ℕ}
    (s u : LocalWord (k :: ks) → ℂ) (c b : Fin k) : ℂ :=
  ∑ z : LocalWord ks, star (s (b,z)) * u (c,z)

theorem conditionalMatrix_trace {k : ℕ} {ks : List ℕ}
    (s u : LocalWord (k :: ks) → ℂ) :
    (∑ i, conditionalMatrix s u i i) = ∑ z, star (s z) * u z := by
  change _ = ∑ z : Fin k × LocalWord ks, star (s z) * u z
  rw [Fintype.sum_prod_type]
  rfl

theorem diagonalIn_conditional {k : ℕ} {ks : List ℕ}
    (s u : LocalWord (k :: ks) → ℂ) (U : Basis k) (a : Fin k) :
    (∑ z, star (localCondition U s a z) * localCondition U u a z) =
      diagonalIn (conditionalMatrix s u) U.coef a := by
  calc
    _ = ∑ z : LocalWord ks, ∑ c : Fin k, ∑ b : Fin k,
          (star (U.coef c a) * (star (s (b,z)) * u (c,z))) * U.coef b a := by
      apply Finset.sum_congr rfl
      intro z _
      simp only [localCondition, star_sum, star_mul, star_star, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ = _ := by
      unfold diagonalIn conditionalMatrix
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro c _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      simp only [Finset.mul_sum, Finset.sum_mul]

theorem localOrthogonalitySplit_proved : LocalOrthogonalitySplit := by
  intro k ks s u h
  obtain ⟨U,hU⟩ := exists_zero_diagonal_basis (conditionalMatrix s u)
    ((conditionalMatrix_trace s u).trans h)
  exact ⟨U, fun a => (diagonalIn_conditional s u U a).trans (hU a)⟩

theorem projective_separation_tree (ks : List ℕ) (s u : LocalWord ks → ℂ)
    (orth : (∑ z, star (s z) * u z) = 0) :
    ∃ (T : LocalProjectiveTree ks) (tag : LocalWord ks → Bool), LeafSeparation T s u tag :=
  separationTree_of_localSplit localOrthogonalitySplit_proved ks s u orth

#print axioms projective_separation_tree
section OrthogonalComponent
variable {ks : List ℕ}

noncomputable def tensorInner (s u : LocalWord ks → ℂ) : ℂ :=
  ∑ z, star (s z) * u z

theorem tensorInner_self (s : LocalWord ks → ℂ) :
    tensorInner s s = (↑(∑ z, ‖s z‖^2) : ℂ) := by
  unfold tensorInner
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
  rfl

theorem tensorInner_residual (s y : LocalWord ks → ℂ)
    (hs : tensorInner s s ≠ 0) :
    let α := tensorInner s y / tensorInner s s
    tensorInner s (fun z => y z - α * s z) = 0 := by
  dsimp only
  have H (c : ℂ) :
      tensorInner s (fun z => y z - c * s z) = tensorInner s y - c * tensorInner s s := by
    simp [tensorInner, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_left_comm]
  rw [H, div_mul_cancel₀ _ hs, sub_self]

theorem exists_projective_crossed_born (s y : LocalWord ks → ℂ)
    (hs : tensorInner s s ≠ 0) :
    ∃ (T : LocalProjectiveTree ks) (tag : LocalWord ks → Bool),
      (∑ l, if tag l then ‖leafAmplitude T.coeff s l‖^2 else 0) = 0 ∧
      (∑ l, if tag l then 0 else ‖leafAmplitude T.coeff y l‖^2) =
        ‖tensorInner s y / tensorInner s s‖^2 * ∑ z, ‖s z‖^2 := by
  let α := tensorInner s y / tensorInner s s
  let u := fun z => y z - α * s z
  obtain ⟨T, tag, hsep⟩ := projective_separation_tree ks s u (tensorInner_residual s y hs)
  have h := T.crossedBorn s u α tag hsep.1 hsep.2
  have hdecomp : (fun z => α*s z + u z) = y := by
    funext z
    simp [u]
  rw [hdecomp] at h
  exact ⟨T,tag,h⟩

end OrthogonalComponent
#print axioms exists_projective_crossed_born



/-- A list of local bases, with one basis at each party’s dimension. -/
def LocalBasisTuple : List ℕ → Type
  | [] => Unit
  | k :: ks => Basis k × LocalBasisTuple ks

/-- The settings of one adaptive path regarded as one ordinary joint setting. -/
def LocalProjectiveTree.freeze {ks : List ℕ} (T : LocalProjectiveTree ks) :
    LocalWord ks → LocalBasisTuple ks :=
  match T with
  | .leaf => fun _ => ()
  | .branch U next => fun a => (U, (next a.1).freeze a.2)

noncomputable def fixedLocalCoeff : {ks : List ℕ} → LocalBasisTuple ks → LocalWord ks → LocalWord ks → ℂ
  | [], _, _, _ => 1
  | _ :: _, U, a, z => star (U.1.coef z.1 a.1) * fixedLocalCoeff U.2 a.2 z.2

theorem LocalProjectiveTree.coeff_eq_freeze {ks : List ℕ} (T : LocalProjectiveTree ks)
    (a z : LocalWord ks) : T.coeff a z = fixedLocalCoeff (T.freeze a) a z := by
  induction T with
  | leaf => rfl
  | branch U next ih =>
    change star (U.coef z.1 a.1) * (next a.1).coeff a.2 z.2 =
      star (U.coef z.1 a.1) * fixedLocalCoeff ((next a.1).freeze a.2) a.2 z.2
    rw [ih]

noncomputable def fixedLocalBorn {ks : List ℕ} (s : LocalWord ks → ℂ)
    (U : LocalBasisTuple ks) (a : LocalWord ks) : ℝ :=
  ‖∑ z, fixedLocalCoeff U a z * s z‖^2

theorem LocalProjectiveTree.leafBorn_eq_fixed {ks : List ℕ} (T : LocalProjectiveTree ks)
    (s : LocalWord ks → ℂ) (a : LocalWord ks) :
    ‖leafAmplitude T.coeff s a‖^2 = fixedLocalBorn s (T.freeze a) a := by
  simp [leafAmplitude, fixedLocalBorn, T.coeff_eq_freeze]

theorem exists_fixed_menu_crossed_born {ks : List ℕ} (s y : LocalWord ks → ℂ)
    (hs : tensorInner s s ≠ 0) :
    ∃ (T : LocalProjectiveTree ks) (tag : LocalWord ks → Bool),
      (∑ l, if tag l then fixedLocalBorn s (T.freeze l) l else 0) = 0 ∧
      (∑ l, if tag l then 0 else fixedLocalBorn y (T.freeze l) l) =
        ‖tensorInner s y / tensorInner s s‖^2 * ∑ z, ‖s z‖^2 := by
  obtain ⟨T, tag, h⟩ := exists_projective_crossed_born s y hs
  exact ⟨T, tag, by simpa only [T.leafBorn_eq_fixed] using h⟩

#print axioms exists_fixed_menu_crossed_born
/-- The prefix no-signalling identities needed for a fixed order. All masses
are unnormalized, so subtrees may be restricted to a fixed earlier outcome. -/
def PrefixNoSignalling :
    {ks : List ℕ} → (LocalBasisTuple ks → LocalWord ks → ℝ) → ℝ → Prop
  | [], p, m => p () () = m
  | k :: ks, p, m => ∀ U : Basis k, ∃ w : Fin k → ℝ, (∑ i, w i) = m ∧
      ∀ i, PrefixNoSignalling (fun V j => p (U,V) (i,j)) (w i)

theorem LocalProjectiveTree.sum_freeze_of_prefixNS {ks : List ℕ} (T : LocalProjectiveTree ks)
    (p : LocalBasisTuple ks → LocalWord ks → ℝ) (m : ℝ)
    (h : PrefixNoSignalling p m) : (∑ a, p (T.freeze a) a) = m := by
  induction T generalizing m with
  | leaf =>
    change (∑ a : Unit, p () a) = m
    exact (Fintype.sum_unique (fun a : Unit => p () a)).trans h
  | @branch k ks U next ih =>
    obtain ⟨w, hw, hbranch⟩ := h U
    change (∑ a : Fin k × LocalWord ks, p (U, (next a.1).freeze a.2) a) = m
    rw [Fintype.sum_prod_type, ← hw]
    exact Finset.sum_congr rfl (fun i _ => ih i _ _ (hbranch i))

section QuantumNSOverlap
variable {ks : List ℕ} {Λ : Type*} [Fintype Λ]

noncomputable def labelledTableMass (T : LocalProjectiveTree ks)
    (tag : LocalWord ks → Bool) (q : LocalBasisTuple ks → LocalWord ks → ℝ) : ℝ :=
  ∑ l, if tag l then q (T.freeze l) l else 0

theorem labelledTableMass_complement (T : LocalProjectiveTree ks)
    (tag : LocalWord ks → Bool) (q : LocalBasisTuple ks → LocalWord ks → ℝ)
    (hq : PrefixNoSignalling q 1) :
    1 - labelledTableMass T tag q = ∑ l, if tag l then 0 else q (T.freeze l) l := by
  apply sub_eq_iff_eq_add.mpr
  rw [labelledTableMass, ← Finset.sum_add_distrib, ← T.sum_freeze_of_prefixNS q 1 hq]
  apply Finset.sum_congr rfl
  intro l _
  cases h : tag l <;> simp [h]

theorem labelledTableMass_domination (T : LocalProjectiveTree ks) (tag : LocalWord ks → Bool)
    (E : Λ → Prop) [DecidablePred E] (w : Λ → ℝ)
    (q : Λ → LocalBasisTuple ks → LocalWord ks → ℝ)
    (p : LocalBasisTuple ks → LocalWord ks → ℝ)
    (h : ∀ U l, (∑ k, if E k then w k * q k U l else 0) ≤ p U l) :
    (∑ k, if E k then w k * labelledTableMass T tag (q k) else 0) ≤
      ∑ l, if tag l then p (T.freeze l) l else 0 := by
  classical
  calc
    _ = ∑ l : LocalWord ks, if tag l then
          (∑ k, if E k then w k * q k (T.freeze l) l else 0) else 0 := by
      unfold labelledTableMass
      trans ∑ k : Λ, ∑ l : LocalWord ks,
          if tag l then (if E k then w k * q k (T.freeze l) l else 0) else 0
      · apply Finset.sum_congr rfl
        intro k _
        by_cases he : E k <;> simp [he, Finset.mul_sum, mul_ite]
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro l _
        cases h : tag l <;> simp [h]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro l _
      cases hh : tag l <;> simp [hh, h]

/-- Projective overlap comparison of two deterministic local outcomes. The
opposite group uses one common nonsignalling box per hidden strategy. -/
theorem singleton_projective_overlap
    (s y : LocalWord ks → ℂ) (hn : tensorInner s s ≠ 0)
    (E F : Λ → Prop) [DecidablePred E] [DecidablePred F]
    (w : Λ → ℝ) (hw : ∀ k, 0 ≤ w k)
    (q : Λ → LocalBasisTuple ks → LocalWord ks → ℝ)
    (qpos : ∀ k U l, 0 ≤ q k U l) (qns : ∀ k, PrefixNoSignalling (q k) 1)
    (hE : ∀ U l, (∑ k, if E k then w k * q k U l else 0) ≤ fixedLocalBorn s U l)
    (hF : ∀ U l, (∑ k, if F k then w k * q k U l else 0) ≤ fixedLocalBorn y U l) :
    (∑ k, if E k ∧ F k then w k else 0) ≤
      ‖tensorInner s y / tensorInner s s‖^2 * ∑ z, ‖s z‖^2 := by
  obtain ⟨T,tag,h₀,hQ⟩ := exists_fixed_menu_crossed_born s y hn
  let lbl k := labelledTableMass T tag (q k)
  have hpos (k : Λ) : 0 ≤ lbl k := by
    unfold lbl labelledTableMass
    exact Finset.sum_nonneg (fun l _ => by split; exact qpos k _ l; rfl)
  have hupper (k : Λ) : lbl k ≤ 1 := by
    apply sub_nonneg.mp
    rw [labelledTableMass_complement T tag (q k) (qns k)]
    exact Finset.sum_nonneg (fun l _ => by split; rfl; exact qpos k _ l)
  have hcomp (k : Λ) :
      1-lbl k = labelledTableMass T (fun l => !tag l) (q k) := by
    rw [labelledTableMass_complement T tag (q k) (qns k)]
    unfold labelledTableMass
    apply Finset.sum_congr rfl
    intro l _
    cases h : tag l <;> simp [h]
  have he := labelledTableMass_domination T tag E w q _ hE
  rw [h₀] at he
  have hf := labelledTableMass_domination T (fun l => !tag l) F w q _ hF
  have hh : (∑ l, if !tag l then fixedLocalBorn y (T.freeze l) l else 0) =
      (∑ l, if tag l then 0 else fixedLocalBorn y (T.freeze l) l) := by
    apply Finset.sum_congr rfl
    intro l _
    cases h : tag l <;> simp [h]
  rw [hh,hQ] at hf
  have hov := overlap_le_cross_mass E F w lbl hw hpos hupper
  simp only [Finset.sum_add_distrib,hcomp] at hov
  exact hov.trans (by simpa [lbl] using add_le_add he hf)
end QuantumNSOverlap

#print axioms singleton_projective_overlap


end SingleCopyGisin

