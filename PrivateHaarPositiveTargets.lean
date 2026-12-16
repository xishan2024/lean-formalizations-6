module

public import PrivateFourPartyPositiveTests
public import PrivateHaarFiniteNet
public import PrivateHaarCompactUnitary

@[expose] public section

namespace SingleCopyGisin.Svetlichny.PrivateFourParty
open scoped BigOperators Topology
open Filter Sphere
noncomputable section
variable {J : Type} [Fintype J] [Nonempty J]

theorem positive_targets_haar (f : J → Vec → ℝ)
    (hf : ∀ i v, dot v v = 1 → 0 ≤ f i v ∧ f i v ≤ 1) (L : ℝ) (hL : 1 ≤ L)
    (hReg : ∀ i t v, dot t t = 1 → dot v v = 1 → (f i t-f i v)^2 ≤ L*distSq t v)
    (hHaar : ∀ (K : ℝ), (positiveTestSystem f hf).Regular K →
      (positiveTestSystem f hf).HaarMeasureEncodingDecay
        (PrivateHaar.haarSphereMean (positiveTestSystem f hf))) :
    Nonempty (PositiveTargets f) := by
  classical
  let T := positiveTestSystem f hf
  obtain ⟨w,hlim,hw,_,hlow⟩ := Rotation.areas T
  let C := (Fintype.card J : ℝ)
  have hC : 0 < C := by dsimp [C]; positivity
  let μ := fun j => C*w (j,true)
  have hReg' : T.Regular (4*L) := by
    apply signedTestSystem_regular
    · linarith
    · intro j t v ht hv
      have he : (2*f j t-1-(2*f j v-1))^2 = 4*(f j t-f j v)^2 := by ring
      rw [he, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hReg j t v ht hv) (by norm_num)
  refine ⟨⟨μ,?_,?_,?_⟩⟩
  · intro κ hκ z U b hb
    let e : J ↪ J × Bool := ⟨fun j => (j,true),fun _ _ he => congrArg Prod.fst he⟩
    have he := hlow κ hκ z (U.map e) (b/C) (fun x hx => by
      rw [Finset.sum_map]
      change b/C ≤ ∑ j ∈ U, (positiveTestSystem f hf).f (j,true) x.val
      simp only [positiveTest_pos_index,← Finset.sum_div]
      exact div_le_div_of_nonneg_right (hb x hx) hC.le)
    rw [Finset.sum_map] at he
    change b/C ≤ (Fintype.card (Sphere.Tag κ):ℝ) * ∑ j ∈ U, w (j,true) at he
    rw [div_le_iff₀ hC] at he
    simp only [μ,← Finset.mul_sum]
    linarith
  · intro c k hc
    by_contra hn
    let W := 1 + ∑ i, |c i|
    have hW : 0 < W := by dsimp [W]; positivity
    let η := |∑ i, c i*μ i - k| / (2*C*W)
    have hη : 0 < η := div_pos (abs_pos.mpr (sub_ne_zero.mpr hn)) (by positivity)
    obtain ⟨δ,hδ,_,P,hP⟩ := hlim η hη
    let _ := P.nonempty.to_subtype
    let q := Distribution.uniform P.points
    let g := fun i => q.mean (fun x => f i (Rotation.point x.val).val)
    have hg (i : J) : Rotation.average T P (i,true) = g i / C := by
      unfold Rotation.average Rotation.response g Distribution.mean
      simp only [T,positiveTest_pos_index,← mul_div_assoc,← Finset.sum_div]
      rfl
    have hclose (i : J) : |g i-μ i| < η*C := by
      have hh := hP (i,true)
      rw [hg] at hh
      have he : g i / C - w (i,true) = (g i-μ i)/C := by dsimp [μ]; field_simp
      rw [he,abs_div,abs_of_pos hC,div_lt_iff₀ hC] at hh
      exact hh
    have hr : ∑ i, c i*g i = k := by
      simp only [g,Distribution.mean,Finset.mul_sum]
      rw [Finset.sum_comm]
      have hh (j : P.points) :
          ∑ i, c i * (q.p j * f i (Rotation.point j.val).val) = q.p j*k := by
        have he : ∑ i, c i*(q.p j*f i (Rotation.point j.val).val) =
            q.p j * ∑ i, c i*f i (Rotation.point j.val).val := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
        rw [he,hc _ (Rotation.point j.val).property]
      simp only [hh,← Finset.sum_mul,q.total,one_mul]
    have hh : |∑ i, c i*μ i - k| ≤ (∑ i, |c i|)*(η*C) := by
      rw [← hr,← Finset.sum_sub_distrib]
      have he (i : J) : c i*μ i-c i*g i = c i*(μ i-g i) := by ring
      simp only [he]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      simp only [abs_mul,abs_sub_comm (μ _) (g _)]
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hclose i).le (abs_nonneg _)
    have hn' : 0 < |∑ i, c i*μ i - k| := abs_pos.mpr (sub_ne_zero.mpr hn)
    have hη' : η*(2*C*W)=|∑ i, c i*μ i - k| :=
      div_mul_cancel₀ _ (by positivity)
    have hle : (∑ i, |c i|)*(η*C) ≤ W*(η*C) :=
      mul_le_mul_of_nonneg_right (show ∑ i, |c i| ≤ W by dsimp [W]; linarith) (by positivity)
    nlinarith [hh.trans hle]
  · intro ε hε
    have hp : 0 < ε/C := div_pos hε hC
    have hH := hHaar (4*L) hReg'
    have heq : w = PrivateHaar.haarSphereMean T :=
      funext (fun i => PrivateHaar.packingLimit_eq_haarSphereMean T hReg' w hlim i)
    rw [← heq] at hH
    filter_upwards [T.privateHaar_large_dimension hReg' hw covariance_decay hH
      (ε/C/2) (by positivity)] with a h
    intro _
    obtain ⟨V,hV⟩ := h
    obtain ⟨U,hU,hVU,hG⟩ := T.neighborhood hReg' V hp hV
    refine ⟨V,U,hU,hVU,?_⟩
    intro W hW B _ M i
    let N := transposeBloch (compress W (productFrame M))
    have hh := hG W hW B M (i,true)
    change |T.average N (i,true)-w (i,true)| < ε/C at hh
    have he : T.average N (i,true) = signedAverage N (f i)/C := by
      simp only [Tests.average,T,positiveTest_pos_index,← mul_div_assoc,← Finset.sum_div,signedAverage]
      rfl
    rw [he] at hh
    have he' : signedAverage N (f i)/C-w (i,true) = (signedAverage N (f i)-μ i)/C := by
      dsimp [μ]
      field_simp
    rw [he',abs_div,abs_of_pos hC,div_lt_div_iff_of_pos_right hC] at hh
    exact hh

end
end SingleCopyGisin.Svetlichny.PrivateFourParty
