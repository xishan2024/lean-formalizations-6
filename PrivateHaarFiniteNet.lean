module
public import SvetlichnyCovariance
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

@[expose] public section
open MeasureTheory Filter
open scoped BigOperators Topology ENNReal
namespace SingleCopyGisin.Svetlichny
namespace Tests
noncomputable section

variable {d n k : ℕ} [NeZero n] {R : Type} [Fintype R] {S : R → Vec → Prop}
variable {w : R → ℝ} {L δ η α : ℝ} (F : Tests S)

/-- The optimizer-net argument uses the actual probability measure;
there is no discretization or finiteness assumption on the encoder law. -/
theorem privateHaar_select_encoder (hr : F.Regular L) (hk : 0<k) (hη : 0≤η)
    (hle : meshError d k L≤η^2) {A : Type} [MeasurableSpace A] (μ : Measure A)
    [IsProbabilityMeasure μ] (V : A → Encoder (triple d)) (ha : 0 ≤ α)
    (ht : ∀ (s : TripleSample d n), BoundedSample s → ∀ i : R,
      μ {a | δ < |empiricalScore (V a) (F.f i) s-w i|} ≤ ENNReal.ofReal α)
    (hc : (Fintype.card R : ℝ)*(2*k+1:ℝ)^(6*d*n)*α<1) :
    ∃ W : Encoder (triple d), ∀ s : TripleSample d n, BoundedSample s →
      ∀ i, |empiricalScore W (F.f i) s-w i| ≤ δ+η := by
  classical
  let E : R × Net.Code d n k → Set A := fun p =>
    {a | ∃ s, BoundedSample s ∧ Net.code k s=p.2 ∧
      δ+η < |empiricalScore (V a) (F.f p.1) s-w p.1|}
  have hp (p : R × Net.Code d n k) : μ (E p) ≤ ENNReal.ofReal α := by
    by_cases h : ∃ s, BoundedSample s ∧ Net.code k s=p.2
    · obtain ⟨t,hg,he⟩ := h
      refine (measure_mono ?_).trans (ht t hg p.1)
      intro a ha'
      obtain ⟨s,_,hs,hbad⟩ := ha'
      have h' := F.along_net hr hk hη hle (V a) p.1 (hs.trans he.symm)
      have hu := abs_sub_le (empiricalScore (V a) (F.f p.1) s)
        (empiricalScore (V a) (F.f p.1) t) (w p.1)
      change δ < |empiricalScore (V a) (F.f p.1) t-w p.1|
      linarith
    · have he : E p=∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro a ha
        change ∃ s, BoundedSample s ∧ Net.code k s=p.2 ∧ _ at ha
        obtain ⟨s,hg,he,_⟩ := ha
        exact h ⟨s,hg,he⟩
      rw [he,measure_empty]
      exact bot_le
  have hs : (∑ p : R × Net.Code d n k, ENNReal.ofReal α) < 1 := by
    have h : ENNReal.ofReal ((Fintype.card (R × Net.Code d n k) : ℝ)*α)<ENNReal.ofReal 1 := by
      apply ENNReal.ofReal_lt_ofReal_iff'.mpr
      constructor
      · simpa only [Fintype.card_prod,Net.card,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,
          Nat.cast_one,Nat.cast_ofNat] using hc
      · norm_num
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,ENNReal.ofReal_one] at h
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using h
  have hBad : μ (⋃ p, E p) < 1 := (measure_iUnion_fintype_le μ E).trans_lt
    ((Finset.sum_le_sum fun p _ => hp p).trans_lt hs)
  have hnot : (⋃ p, E p) ≠ Set.univ := fun h => (not_lt_of_ge
    (by rw [h]; exact le_of_eq measure_univ.symm)) hBad
  obtain ⟨a,ha⟩ := (Set.ne_univ_iff_exists_notMem _).mp hnot
  refine ⟨V a,fun s hs i => le_of_not_gt fun h => ha ?_⟩
  apply Set.mem_iUnion.mpr
  exact ⟨(i,Net.code k s),s,hs,rfl,h⟩

/-- Direct law-level version of the large-dimension bound used for the
two new Haar proofs. -/
def HaarMeasureEncodingDecay (F : Tests S) (w : R → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ᶠ a : ℕ in atTop, ∀ [NeZero a],
    ∃ (A : Type) (_ : MeasurableSpace A) (μ : Measure A) (_ : IsProbabilityMeasure μ)
      (V : A → Encoder (triple (a^2))),
      ∀ s : TripleSample (a^2) (a^3), BoundedSample s → ∀ i : R,
        μ {b | δ < |empiricalScore (V b) (F.f i) s-w i|} ≤
          ENNReal.ofReal (2*Real.exp (-(c*(↑(a^2 : ℕ) : ℝ)^3)))

/-- Absorb the fixed two-sided prefactor by weakening the exponential rate. -/
theorem privateHaar_decay_of_four (h : ∀ δ : ℝ, 0 < δ →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ a : ℕ in atTop, ∀ [NeZero a],
    ∃ (A : Type) (_ : MeasurableSpace A) (μ : Measure A) (_ : IsProbabilityMeasure μ)
      (V : A → Encoder (triple (a^2))),
      ∀ s : TripleSample (a^2) (a^3), BoundedSample s → ∀ i : R,
        μ {b | δ < |empiricalScore (V b) (F.f i) s-w i|} ≤
          ENNReal.ofReal (4*Real.exp (-(c*(↑(a^2 : ℕ) : ℝ)^3)))) :
    F.HaarMeasureEncodingDecay w := by
  intro δ hδ
  obtain ⟨c,hc,h⟩ := h δ hδ
  refine ⟨c/2,by positivity,?_⟩
  obtain ⟨B, hB⟩ := exists_nat_gt (2*Real.log 2/c)
  filter_upwards [h,eventually_ge_atTop B,eventually_ge_atTop (1:ℕ)] with a h ha ha₁
  intro _
  obtain ⟨A,_,μ,_,V,hV⟩ := h
  have hle : (a:ℝ) ≤ (↑(a^2:ℕ):ℝ)^3 := by
    have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha₁
    have h₁ : (a:ℝ) ≤ (a:ℝ)^2 := by nlinarith [mul_nonneg (show 0 ≤ (a:ℝ) by positivity) (sub_nonneg.mpr ha')]
    have h₂ : (1:ℝ) ≤ (a:ℝ)^2 := ha'.trans h₁
    push_cast
    exact h₁.trans (le_self_pow₀ h₂ (by norm_num : 3 ≠ 0))
  have hA : (2*Real.log 2/c) < (↑(a^2:ℕ):ℝ)^3 :=
    hB.trans_le ((by exact_mod_cast ha : (B:ℝ) ≤ a).trans hle)
  have hx : Real.log 2 ≤ (c/2)*(↑(a^2:ℕ):ℝ)^3 := by
    have h' := (div_lt_iff₀ hc).mp hA
    linarith
  have hy : Real.exp (-((c/2)*(↑(a^2:ℕ):ℝ)^3)) ≤ 1/2 := by
    calc
      _ ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (neg_le_neg hx)
      _ = _ := by rw [Real.exp_neg,Real.exp_log (by norm_num : 0 < (2:ℝ))]; norm_num
  refine ⟨A,inferInstance,μ,inferInstance,V,fun s hs i => (hV s hs i).trans ?_⟩
  apply ENNReal.ofReal_le_ofReal
  rw [show -(c*(↑(a^2:ℕ):ℝ)^3) = -((c/2)*(↑(a^2:ℕ):ℝ)^3) +
       -((c/2)*(↑(a^2:ℕ):ℝ)^3) by ring,Real.exp_add]
  nlinarith [mul_le_mul_of_nonneg_left hy (Real.exp_nonneg (-((c/2)*(↑(a^2:ℕ):ℝ)^3)))]

theorem privateHaar_large_dimension (hr : F.Regular L) (hw : ∀ i,0≤w i ∧ w i≤1)
    (ht : CovarianceDecay) (hv : F.HaarMeasureEncodingDecay w) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ a : ℕ in atTop, ∃ V : Encoder (triple (a^2)), F.Accurate w V ε := by
  obtain ⟨r,hr₀,hr₁,ht⟩ := ht
  have he : 0<ε/4 := by positivity
  obtain ⟨c,hc,hv⟩ := hv _ he
  filter_upwards [eventually_gt_atTop 0,ht,hv,mesh_rate L he,sample_rate hr₀ hr₁ hε,
    entropy_rate (Fintype.card R) hc] with a ha ht hv hm hs hn
  let _ : NeZero a := ⟨ha.ne'⟩
  obtain ⟨A,_,μ,_,V,hV⟩ := hv
  obtain ⟨W,hW⟩ := F.privateHaar_select_encoder hr (pow_pos ha 10) he.le hm μ V (by positivity) hV hn
  exact ⟨W,F.accurate_of_empirical ht hw (add_nonneg he.le he.le) hs W hW⟩

theorem privateHaar_four_and_qubits {m : ℕ} (C : Tiling w S m) (hw : ∀ i,0<w i)
    (hr : F.Regular L) (ht : CovarianceDecay) (hv : F.HaarMeasureEncodingDecay w) :
    ∀ᶠ j : ℕ in atTop, ∃ (V : Encoder (triple (2^(j*2)))) (W : Encoder (qubits (3*(j*2)))),
      (Genuine (encoded V) ∧ POVMLocal V ∧ FrameLocal V) ∧
        (Genuine (encoded W) ∧ POVMLocal W ∧ FrameLocal W) := by
  have hb (i) : 0≤w i ∧ w i≤1 :=
    ⟨(hw i).le,(Finset.single_le_sum (f:=w) (fun i _ => (hw i).le)
      (Finset.mem_univ i)).trans_eq C.sum⟩
  obtain ⟨ε,hε,he⟩ := F.genuine C hw hr
  have hu := (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2)).eventually
    (F.privateHaar_large_dimension hr hb ht hv ε hε)
  filter_upwards [hu,eventually_gt_atTop 0] with j h hj
  rw [← pow_mul] at h
  obtain ⟨U,hU⟩ := h
  have hd : 2≤2^(j*2) := by
    simpa using (Nat.pow_le_pow_right (by decide : 0<2) (show 1≤j*2 by omega))
  obtain ⟨V,hV⟩ := he (d:=triple (2^(j*2))) (fun _ => hd) U hU
  obtain ⟨W,hW⟩ := he (d:=qubits (3*(j*2))) (fun _ => le_rfl) _ hU.split
  exact ⟨V,W,hV,hW⟩

#print axioms privateHaar_select_encoder
#print axioms privateHaar_four_and_qubits
end
end Tests
end SingleCopyGisin.Svetlichny
