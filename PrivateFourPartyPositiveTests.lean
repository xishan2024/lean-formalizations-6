module

public import PrivateFourPartyUniform

@[expose] public section

namespace SingleCopyGisin.Svetlichny.PrivateFourParty
open scoped BigOperators Topology
open Filter Sphere
noncomputable section
variable {J : Type} [Fintype J] [Nonempty J]

/-- Positive calibrated tests preserve lower-area certificates for test
sums as well as simultaneous two-sided concentration. -/
def positiveTestSystem (f : J → Vec → ℝ)
    (hf : ∀ i v, dot v v = 1 → 0 ≤ f i v ∧ f i v ≤ 1) :
    Tests (fun (_ : J × Bool) (_ : Vec) => True) :=
  signedTestSystem (fun j v => 2*f j v - 1) fun i v hv =>
    abs_le.mpr ⟨by linarith [(hf i v hv).1],by linarith [(hf i v hv).2]⟩

theorem positiveTest_pos_index (f : J → Vec → ℝ)
    (hf : ∀ i v, dot v v = 1 → 0 ≤ f i v ∧ f i v ≤ 1) (i : J) (v : Vec) :
    (positiveTestSystem f hf).f (i,true) v = f i v / (Fintype.card J:ℝ) := by
  change (1+(2*f i v - 1))/(2*(Fintype.card J:ℝ)) = _
  have h : (Fintype.card J : ℝ) ≠ 0 := by positivity
  field_simp [h]
  ring

structure PositiveTargets (f : J → Vec → ℝ) where
  μ : J → ℝ
  lower : ∀ (κ : ℕ), 0 < κ → ∀ (z : Sphere) (T : Finset J) (b : ℝ),
    (∀ x : Sphere, Sphere.square x z ≤ 13/(κ:ℝ)^2 → b ≤ ∑ j ∈ T, f j x.val) →
      b ≤ (Fintype.card (Sphere.Tag κ):ℝ) * ∑ j ∈ T, μ j
  linear : ∀ (c : J → ℝ) (k : ℝ), (∀ v, dot v v = 1 → ∑ j, c j*f j v = k) →
    ∑ j, c j*μ j = k
  accurate : ∀ ε : ℝ, 0 < ε →
    ∀ᶠ a : ℕ in atTop, Even a → ∃ (V : Encoder (triple (a^2)))
      (U : Set (Word (triple (a^2)) → Fin 2 → ℂ)), IsOpen U ∧ V.row ∈ U ∧
      ∀ W : Encoder (triple (a^2)), W.row ∈ U →
      ∀ (B : Fin 3 → Type) [∀ i, Fintype (B i)]
        (M : ∀ i, Frame (Fin (a^2)) (B i)) (j : J),
      |signedAverage (transposeBloch (compress W (productFrame M))) (f j)-μ j| < ε

theorem positive_targets (f : J → Vec → ℝ)
    (hf : ∀ i v, dot v v = 1 → 0 ≤ f i v ∧ f i v ≤ 1) (L : ℝ) (hL : 1 ≤ L)
    (hReg : ∀ i t v, dot t t = 1 → dot v v = 1 → (f i t-f i v)^2 ≤ L*distSq t v) :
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
    filter_upwards [Rotation.accurate T hReg' hw hlim (ε/C/2) (by positivity)] with a h ha
    obtain ⟨V,hV⟩ := h ha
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
