module

public import PrivateHaarQRTransport
public import SvetlichnyEmpirical
public import PrivateHaarGaussianRotation

@[expose] public section

namespace SingleCopyGisin.Svetlichny.PrivateHaar
open MeasureTheory
open scoped InnerProductSpace

variable {d n : ℕ} [NeZero d] [NeZero n]
variable {R : Type} [Fintype R] {S : R → Vec → Prop} {L : ℝ}
local notation "Z" => Word (triple d)
local notation "V" => EuclideanSpace ℂ Z
local notation "W" => WithLp 2 (V × V)
noncomputable local instance : InnerProductSpace ℝ V := InnerProductSpace.rclikeToReal ℂ V

noncomputable def frameEncoder (v : Fin 2 → V) (hv : Orthonormal ℂ v) : Encoder (triple d) where
  row z i := (v i).ofLp z
  complete i j := by
    have h := orthonormal_iff_ite.mp hv i j
    simpa only [PiLp.inner_apply, RCLike.inner_apply', starRingEnd_apply] using h

noncomputable def frameRawScore (F : Tests S) (i : R) (s : TripleSample d n)
    (v : Fin 2 → V) : ℝ :=
  (Distribution.uniform (Fin 3 → Fin n)).mean fun x =>
    (d:ℝ)^3 * moment (F.f i) (fun j => ∑ z, productRay (Distribution.select s x) z * (v j).ofLp z)

theorem frameRawScore_encoder (F : Tests S) (i : R) (s : TripleSample d n)
    (v : Fin 2 → V) (hv : Orthonormal ℂ v) :
    frameRawScore F i s v = empiricalScore (frameEncoder v hv) (F.f i) s := rfl

theorem frameRawScore_continuous (F : Tests S) (hr : F.Regular L) (i : R)
    (s : TripleSample d n) : Continuous (frameRawScore F i s) := by
  unfold frameRawScore Distribution.mean
  apply continuous_finsetSum
  intro x _
  apply continuous_const.mul (continuous_const.mul _)
  apply (regular_moment_continuous F hr i).comp
  apply continuous_pi
  intro j
  exact continuous_finsetSum _ fun z _ =>
    continuous_const.mul ((PiLp.continuous_apply _ _ z).comp (continuous_apply j))

theorem frameRawScore_bounded (F : Tests S) (i : R) {s : TripleSample d n}
    (hs : BoundedSample s) (v : Fin 2 → V) (hv : Orthonormal ℂ v) :
    |frameRawScore F i s v| ≤ 8 := by
  rw [frameRawScore_encoder _ _ _ _ hv]
  let A := frameEncoder v hv
  have h0 := (F.empirical_range A i s).1
  rw [abs_of_nonneg h0]
  have hp := hs.projection A
  unfold empiricalScore
  change (Distribution.uniform (Fin 3 → Fin n)).mean
    (fun x => (d:ℝ)^3 * moment (F.f i) (projectRay A (Distribution.select s x))) ≤ 8
  rw [Distribution.mean_mul]
  have hpoint (x : Fin 3 → Fin n) :
      moment (F.f i) (projectRay A (Distribution.select s x)) ≤
        energy (projectRay A (Distribution.select s x)) / 2 := by
    unfold moment
    exact mul_le_of_le_one_right (div_nonneg (energy_nonneg _) (by norm_num)) (F.bound i _ (spin_unit _))
  have hm : (Distribution.uniform (Fin 3 → Fin n)).mean
      (fun x => moment (F.f i) (projectRay A (Distribution.select s x))) ≤ (16/(d:ℝ)^3)/2 := by
    calc
      _ ≤ (Distribution.uniform (Fin 3 → Fin n)).mean
          (fun x => energy (projectRay A (Distribution.select s x))/2) := by
          unfold Distribution.mean
          exact Finset.sum_le_sum fun x _ =>
            mul_le_mul_of_nonneg_left (hpoint x) ((Distribution.uniform (Fin 3 → Fin n)).nonneg x)
      _ = ((Distribution.uniform (Fin 3 → Fin n)).mean
          (fun x => energy (projectRay A (Distribution.select s x))))/2 := by
          simp only [div_eq_mul_inv, mul_comm _ ((2:ℝ)⁻¹), Distribution.mean_mul]
      _ ≤ _ := by linarith
  refine (mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq ?_
  have hd : (d:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  field_simp
  <;> ring

theorem frameRawScore_diff_sq (F : Tests S) (hr : F.Regular L) (i : R)
    {s : TripleSample d n} (hs : BoundedSample s) (v w : Fin 2 → V)
    (hv : Orthonormal ℂ v) (hw : Orthonormal ℂ w) :
    (frameRawScore F i s v - frameRawScore F i s w)^2 ≤
      256*L*(‖v 0-w 0‖^2 + ‖v 1-w 1‖^2) := by
  rw [frameRawScore_encoder _ _ _ _ hv, frameRawScore_encoder _ _ _ _ hw]
  have H := F.empirical_lipschitz hr i hs (frameEncoder v hv) (frameEncoder w hw)
  apply H.trans_eq
  congr 1
  simp only [gap,frameEncoder,Fin.sum_univ_two,PiLp.norm_sq_eq_of_L2,WithLp.ofLp_sub]
  rw [Finset.sum_add_distrib]
  rfl

#print axioms frameRawScore_continuous
#print axioms frameRawScore_bounded
#print axioms frameRawScore_diff_sq

noncomputable def qrEmpiricalLipConstant (L a b T : ℝ) : NNReal :=
  (16 * Real.sqrt L * (2/a + 4/b + 8*T/(a*b))).toNNReal

theorem qrEmpirical_lipschitz (F : Tests S) (hr : F.Regular L) (i : R)
    {s : TripleSample d n} (hs : BoundedSample s) {a b T : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hT : 0 ≤ T) :
    LipschitzOnWith (qrEmpiricalLipConstant L a b T)
      (frameRawScore F i s ∘ qrPair ∘ (WithLp.ofLp : W → V × V))
      ((WithLp.ofLp : W → V × V) ⁻¹' gaussianQRGood a b T) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  let p : V × V := x.ofLp
  let q : V × V := y.ofLp
  have hp := gaussianQRGood_rank ha hb p hx
  have hq := gaussianQRGood_rank ha hb q hy
  have H := qrTwoColumns_goodNorm_gap ha hb hx.1 hq.1 hx.2.2 hq.2 hy.2.1
  have D₁ : ‖p.1-q.1‖ ≤ dist x y := by
    rw [dist_eq_norm]
    exact WithLp.norm_fst_le V (x-y)
  have D₂ : ‖p.2-q.2‖ ≤ dist x y := by
    rw [dist_eq_norm]
    exact WithLp.norm_snd_le V (x-y)
  let v := qrPair p
  let w := qrPair q
  have h₁ : ‖v 0-w 0‖ ≤ (2/a)*dist x y :=
    H.1.trans (mul_le_mul_of_nonneg_left D₁ (by positivity))
  have h₂ : ‖v 1-w 1‖ ≤ (4/b + 8*T/(a*b))*dist x y := by
    apply H.2.trans
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left D₂ (by positivity))
      (mul_le_mul_of_nonneg_left D₁ (by positivity))
  have hsum : ‖v 0-w 0‖ + ‖v 1-w 1‖ ≤ (2/a + 4/b + 8*T/(a*b))*dist x y := by
    linarith [add_le_add h₁ h₂]
  have hsqrt : 0 ≤ Real.sqrt L := Real.sqrt_nonneg _
  have hL : 0 ≤ L := zero_le_one.trans hr.1
  have hsumsq : ‖v 0-w 0‖^2 + ‖v 1-w 1‖^2 ≤
      ((2/a + 4/b + 8*T/(a*b))*dist x y)^2 := by
    calc
      _ ≤ (‖v 0-w 0‖ + ‖v 1-w 1‖)^2 := by nlinarith [norm_nonneg (v 0-w 0),norm_nonneg (v 1-w 1)]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hsum 2
  have hs := (frameRawScore_diff_sq F hr i hs v w (qrPair_orthonormal p hp.1 hp.2)
    (qrPair_orthonormal q hq.1 hq.2)).trans
      (mul_le_mul_of_nonneg_left hsumsq (by positivity : 0 ≤ 256*L))
  change dist (frameRawScore F i s v) (frameRawScore F i s w) ≤ _
  rw [Real.dist_eq]
  have hK : 0 ≤ 16 * Real.sqrt L * (2/a + 4/b + 8*T/(a*b)) := by positivity
  change |_| ≤ ↑(qrEmpiricalLipConstant L a b T) * dist x y
  rw [qrEmpiricalLipConstant, Real.toNNReal_of_nonneg hK]
  apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
  rw [sq_abs]
  convert hs using 1
  change ((16 * Real.sqrt L * (2/a + 4/b + 8*T/(a*b))) * dist x y)^2 = _
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hL]
  ring

#print axioms qrEmpirical_lipschitz


open ProbabilityTheory
attribute [local instance] unitaryMeasurableSpace unitaryBorelSpace unitaryCompactSpace

theorem qrEmpirical_haar_signedTail (F : Tests S) (hr : F.Regular L) (i : R)
    {s : TripleSample d n} (hs : BoundedSample s) (j : Fin 2 ↪ Z) (σ : ℝ) (hσ : |σ| = 1) {a b T r : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hT : 0 ≤ T)
    (hp : unitaryGaussianPair (gaussianQRGood (n:=Z) a b T) ≠ 0)
    (hδ : 16*(unitaryGaussianPair ((gaussianQRGood (n:=Z) a b T)ᶜ)).toReal < r) :
    let G := gaussianQRGood (n:=Z) a b T
    let K := (qrEmpiricalLipConstant L a b T : ℝ)
    let δ := 16*(unitaryGaussianPair Gᶜ).toReal
    let μ := unitaryHaar (n:=Z)
    let score := fun U : Matrix.unitaryGroup Z ℂ =>
      σ * frameRawScore F i s (U • (EuclideanSpace.basisFun Z ℂ ∘ j))
    let m := ∫ U, score U ∂μ
    μ {U | m+r ≤ score U} ≤
      (unitaryGaussianPair G)⁻¹ * ENNReal.ofReal (Real.exp (-(r-δ)^2/(2*(K*(Real.pi/2))^2))) := by
  let G := gaussianQRGood (n:=Z) a b T
  let ν := stdGaussian W
  let t : W → V × V := WithLp.ofLp
  let G' := t ⁻¹' G
  let q := (qrPair : V × V → Fin 2 → V) ∘ t
  let μ := unitaryHaar (n:=Z)
  let J (U : Matrix.unitaryGroup Z ℂ) : Fin 2 → V := U • (EuclideanSpace.basisFun Z ℂ ∘ j)
  let f := fun v => σ * frameRawScore F i s v
  have hf : Measurable f := measurable_const.mul (frameRawScore_continuous F hr i s).measurable
  have ht : Measurable t := (MeasurableEquiv.toLp 2 (V × V)).symm.measurable
  have htmap : ν.map t = unitaryGaussianPair := stdGaussian_prod_ofLp
  have hG := gaussianQRGood_measurable (n:=Z) a b T
  have hG' : MeasurableSet G' := ht hG
  have hvG : ν G' = unitaryGaussianPair G := by rw [← htmap, Measure.map_apply ht hG]
  have hvGc : ν G'ᶜ = unitaryGaussianPair Gᶜ := by
    rw [← htmap, Measure.map_apply ht hG.compl]
    rfl
  have hq : Measurable q := measurable_qrPair.comp ht
  have hJ : Measurable J := measurable_unitaryFrameAction.comp (measurable_id.prodMk measurable_const)
  have hK : 0 < qrEmpiricalLipConstant L a b T := by
    apply Real.toNNReal_pos.mpr
    have hL : 0 < L := zero_lt_one.trans_le hr.1
    positivity
  have hfb (x : W) (hx : x ∈ G') : |f (q x)| ≤ 8 := by
    change |σ * frameRawScore F i s (q x)| ≤ 8
    rw [abs_mul, hσ, one_mul]
    exact frameRawScore_bounded F i hs _ (qrPair_orthonormal _
      (gaussianQRGood_rank ha hb _ hx).1 (gaussianQRGood_rank ha hb _ hx).2)
  have hlip : LipschitzOnWith (qrEmpiricalLipConstant L a b T) (f ∘ q) G' := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    change dist (σ * frameRawScore F i s (q x)) (σ * frameRawScore F i s (q y)) ≤ _
    rw [Real.dist_eq, ← mul_sub, abs_mul, hσ, one_mul, ← Real.dist_eq]
    exact (qrEmpirical_lipschitz F hr i hs ha hb hT).dist_le_mul x hx y hy
  have h := gaussian_conditioned_score_tail hG' (hvG ▸ hp) q hq f
    hf hK (by norm_num) hlip hfb
    (show 2*8*(ν G'ᶜ).toReal < r by rw [show (2:ℝ)*8=16 by norm_num, hvGc]; exact hδ)
  change let ρ := Measure.map q ((ν G')⁻¹ • ν.restrict G')
         ρ {x | (∫ v, f v ∂ρ)+r ≤ f x} ≤ _ at h
  dsimp only at h
  have hres : (ν.restrict G').map t = unitaryGaussianPair.restrict G := by
    rw [← Measure.restrict_map ht hG, htmap]
  have hρ : Measure.map q ((ν G')⁻¹ • ν.restrict G') = μ.map J := by
    rw [show q = (qrPair : V × V → Fin 2 → V) ∘ t from rfl,
      ← Measure.map_map measurable_qrPair ht, Measure.map_smul, hres, hvG]
    · exact unitaryGaussianPair_good_qr_map j ha hb hp
    · exact ht.aemeasurable
  rw [hρ, hvG, hvGc, integral_map hJ.aemeasurable
    hf.aestronglyMeasurable,
    Measure.map_apply hJ (measurableSet_le measurable_const hf)] at h
  convert h using 1 <;> norm_num [f,J,μ,G,Set.preimage]

#print axioms qrEmpirical_haar_signedTail

end SingleCopyGisin.Svetlichny.PrivateHaar

