module

public import PrivateHaarEmpiricalTail
public import PrivateHaarQRGood

@[expose] public section

namespace SingleCopyGisin.Svetlichny.PrivateHaar
open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace
attribute [local instance] unitaryMeasurableSpace unitaryBorelSpace unitaryCompactSpace
variable {d n : ℕ} [NeZero d] [NeZero n]
variable {R : Type} [Fintype R] {S : R → Vec → Prop} {L : ℝ}
local notation "Z" => Word (triple d)
local notation "V" => EuclideanSpace ℂ Z
noncomputable local instance : InnerProductSpace ℝ V := InnerProductSpace.rclikeToReal ℂ V
open scoped ENNReal
open Set

noncomputable def qrUniformScoreC (L : ℝ) := 1728 * Real.sqrt L * (Real.pi / 2)

theorem qrEmpirical_card_lip_le (L : ℝ) (hL : 0 ≤ L) {N : ℕ} (hN : 2 ≤ N) :
    (qrEmpiricalLipConstant L (qrRadiusA N) (qrRadiusB N) (qrRadiusT N) : ℝ)
      * (Real.pi / 2) ≤ qrUniformScoreC L / Real.sqrt N := by
  let u := Real.sqrt (N:ℝ)
  let a := qrRadiusA N
  let b := qrRadiusB N
  let T := qrRadiusT N
  have hu : 0 < u := Real.sqrt_pos.2 (by exact_mod_cast show 0 < N by omega)
  obtain ⟨ha,hb,hT⟩ := qrRadii_bounds hN
  have ha' : 0 < a := (half_pos hu).trans_le ha
  have hb' : 0 < b := (half_pos hu).trans_le hb
  have hTp : 0 ≤ T := Real.sqrt_nonneg _
  have h1 : 2/a ≤ 4/u := (div_le_div_iff₀ ha' hu).2 (by linarith)
  have h2 : 4/b ≤ 8/u := (div_le_div_iff₀ hb' hu).2 (by linarith)
  have h3 : 8*T/(a*b) ≤ 96/u := by
    apply (div_le_div_iff₀ (mul_pos ha' hb') hu).2
    have hmul := mul_le_mul ha hb (by positivity : 0 ≤ u/2) ha'.le
    have hTmul := mul_le_mul_of_nonneg_right hT (show 0 ≤ u from hu.le)
    nlinarith
  have hsum : 2/a+4/b+8*T/(a*b) ≤ 108/u :=
    (add_le_add (add_le_add h1 h2) h3).trans_eq (by ring)
  unfold qrEmpiricalLipConstant qrUniformScoreC
  rw [Real.toNNReal_of_nonneg (show 0 ≤ 16 * Real.sqrt L * (2/a+4/b+8*T/(a*b)) by positivity)]
  change 16*Real.sqrt L*(2/a+4/b+8*T/(a*b))*(Real.pi/2) ≤ 1728*Real.sqrt L*(Real.pi/2)/u
  calc
    _ ≤ 16*Real.sqrt L*(108/u)*(Real.pi/2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (by positivity)) (by positivity)
    _ = _ := by ring

theorem qrEmpirical_card_signedTail (F : Tests S) (hr : F.Regular L) (i : R)
    {s : TripleSample d n} (hs : BoundedSample s) (j : Fin 2 ↪ Z)
    (σ : ℝ) (hσ : |σ| = 1) {r : ℝ} (hr' : 0 < r)
    (hN : 2 ≤ Fintype.card Z)
    (hbad : qrBadBound (Fintype.card Z) ≤ ENNReal.ofReal (min (1/2) (r/32))) :
    let μ := unitaryHaar (n:=Z)
    let score := fun U : Matrix.unitaryGroup Z ℂ =>
      σ * frameRawScore F i s (U • (EuclideanSpace.basisFun Z ℂ ∘ j))
    let m := ∫ U, score U ∂μ
    μ {U | m+r ≤ score U} ≤
      2 * ENNReal.ofReal (Real.exp (-(r^2/(8*(qrUniformScoreC L)^2))*(Fintype.card Z))) := by
  let N := Fintype.card Z
  let γ : Measure (V × V) := unitaryGaussianPair
  let G := qrCardGood Z
  let a := qrRadiusA N
  let b := qrRadiusB N
  let T := qrRadiusT N
  let D := qrUniformScoreC L
  let k := (qrEmpiricalLipConstant L a b T : ℝ)*(Real.pi/2)
  haveI : IsProbabilityMeasure γ := by dsimp [γ,unitaryGaussianPair]; infer_instance
  have hε : γ Gᶜ ≤ ENNReal.ofReal (min (1/2) (r/32)) :=
    (qrCardGood_badBound (n:=Z)).trans hbad
  have h₁ := hε.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))
  have h₂ := hε.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))
  have hx : (γ Gᶜ).toReal ≤ 1/2 := by
    have h := ENNReal.toReal_mono (ENNReal.ofReal_ne_top) h₁
    rwa [ENNReal.toReal_ofReal (by norm_num)] at h
  have hy : (γ Gᶜ).toReal ≤ r/32 := by
    have h := ENNReal.toReal_mono (ENNReal.ofReal_ne_top) h₂
    rwa [ENNReal.toReal_ofReal (by positivity)] at h
  have hm : (γ G).toReal + (γ Gᶜ).toReal = 1 := by
    have hh := congrArg ENNReal.toReal (measure_add_measure_compl (μ:=γ) (qrCardGood_measurable (n:=Z)))
    rwa [measure_univ,ENNReal.toReal_one,ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hh
  have hz : 1/2 ≤ (γ G).toReal := by linarith
  have hp : γ G ≠ 0 := by intro e; norm_num [e] at hz
  have hinv : (γ G)⁻¹ ≤ 2 := by
    have hi : (2:ENNReal)⁻¹ ≤ γ G := by
      rw [← ENNReal.ofReal_toReal (show (2:ENNReal)⁻¹ ≠ ⊤ by norm_num)]
      apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).2
      simpa using hz
    simpa using ENNReal.inv_le_inv' hi
  have hL : 0 < L := zero_lt_one.trans_le hr.1
  have hNreal : 0 < (N:ℝ) := by exact_mod_cast show 0 < N by omega
  have hu : 0 < Real.sqrt N := Real.sqrt_pos.2 hNreal
  obtain ⟨ha,hb,_⟩ := qrRadii_bounds hN
  have ha' : 0 < a := (half_pos hu).trans_le ha
  have hb' : 0 < b := (half_pos hu).trans_le hb
  have hT : 0 ≤ T := Real.sqrt_nonneg _
  have hD : 0 < D := by unfold D qrUniformScoreC; positivity
  have hk : 0 < k := by
    unfold k qrEmpiricalLipConstant
    rw [Real.toNNReal_of_nonneg (by positivity)]
    change 0 < 16 * Real.sqrt L * (2/a+4/b+8*T/(a*b)) * (Real.pi/2)
    positivity
  have hk' : k ≤ D / Real.sqrt N := qrEmpirical_card_lip_le L hL.le hN
  have he : 16*(γ Gᶜ).toReal < r := by linarith
  have hg : G = gaussianQRGood a b T := qrCardGood_eq
  have H := qrEmpirical_haar_signedTail F hr i hs j σ hσ ha' hb' hT
    (hg ▸ hp) (hg ▸ he)
  rw [← hg] at H
  apply H.trans
  apply mul_le_mul' hinv
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.2
  have hratio : r*Real.sqrt N/(2*D) ≤ (r-16*(γ Gᶜ).toReal)/k := by
    apply (div_le_div_iff₀ (by positivity) hk).2
    have ht := (le_div_iff₀ hu).1 hk'
    have hmul := mul_le_mul_of_nonneg_left ht hr'.le
    have hδ : r ≤ 2*(r-16*(γ Gᶜ).toReal) := by linarith
    have hm2 := mul_le_mul_of_nonneg_right hδ hD.le
    nlinarith
  have hsq := pow_le_pow_left₀ (show 0 ≤ r*Real.sqrt N/(2*D) by positivity) hratio 2
  change -(r-16*(γ Gᶜ).toReal)^2/(2*k^2) ≤ -(r^2/(8*D^2))*(N:ℝ)
  have hf₁ : -(r-16*(γ Gᶜ).toReal)^2/(2*k^2) = -(((r-16*(γ Gᶜ).toReal)/k)^2)/2 := by
    field_simp
  have hf₂ : -(r^2/(8*D^2))*(N:ℝ) = -((r*Real.sqrt N/(2*D))^2)/2 := by
    rw [div_pow,mul_pow,Real.sq_sqrt hNreal.le]
    ring
  rw [hf₁,hf₂]
  linarith

#print axioms qrEmpirical_card_lip_le
#print axioms qrEmpirical_card_signedTail


/-- Two-sided quantitative concentration for the exact existing empirical
    score under the normalized Haar law on full finite unitary matrices. -/
theorem qrEmpirical_card_absTail (F : Tests S) (hr : F.Regular L) (i : R)
    {s : TripleSample d n} (hs : BoundedSample s) (j : Fin 2 ↪ Z)
    {r : ℝ} (hr' : 0 < r) (hN : 2 ≤ Fintype.card Z)
    (hbad : qrBadBound (Fintype.card Z) ≤ ENNReal.ofReal (min (1/2) (r/32))) :
    let μ := unitaryHaar (n:=Z)
    let score := fun U : Matrix.unitaryGroup Z ℂ =>
      frameRawScore F i s (U • (EuclideanSpace.basisFun Z ℂ ∘ j))
    let m := ∫ U, score U ∂μ
    μ {U | r ≤ |score U-m|} ≤
      4 * ENNReal.ofReal (Real.exp (-(r^2/(8*(qrUniformScoreC L)^2))*(Fintype.card Z))) := by
  let μ := unitaryHaar (n:=Z)
  let f (U : Matrix.unitaryGroup Z ℂ) :=
    frameRawScore F i s (U • (EuclideanSpace.basisFun Z ℂ ∘ j))
  let m := ∫ U, f U ∂μ
  let A := {U | m+r ≤ f U}
  let B := {U | -m+r ≤ -f U}
  let p := ENNReal.ofReal (Real.exp (-(r^2/(8*(qrUniformScoreC L)^2))*(Fintype.card Z)))
  have hA : μ A ≤ 2*p := by
    simpa [A,p,μ,m,f] using qrEmpirical_card_signedTail F hr i hs j 1 (by norm_num) hr' hN hbad
  have hB : μ B ≤ 2*p := by
    simpa [B,p,μ,m,f,integral_neg] using qrEmpirical_card_signedTail F hr i hs j (-1) (by norm_num) hr' hN hbad
  have he : {U | r ≤ |f U-m|} = A ∪ B := by
    ext U
    change r ≤ |f U-m| ↔ m+r ≤ f U ∨ -m+r ≤ -f U
    rw [le_abs]
    constructor
    · rintro (h|h)
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    · rintro (h|h)
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
  change μ {U | r ≤ |f U-m|} ≤ 4*p
  rw [he]
  exact (measure_union_le A B).trans ((add_le_add hA hB).trans_eq (by ring))

#print axioms qrEmpirical_card_absTail

end SingleCopyGisin.Svetlichny.PrivateHaar
