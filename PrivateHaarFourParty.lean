module
public import PrivateFourPartyOverlapCalibration
public import PrivateHaarPositiveTargets
public import PrivateFourPartyFromCaps
public import PrivateFourPartyTree
public import SvetlichnyReduction

@[expose] public section
namespace SingleCopyGisin.Svetlichny.PrivateFourParty
open Sphere Filter
open scoped Matrix Topology
noncomputable section

set_option maxHeartbeats 900000 in
/-- Appendix A, equations (A2)–(A5): one genuinely four-partite vector,
one fixed one-versus-three cut, and all finite-outcome local POVMs.
The locality proof uses the positive-part layer routing and two-disk
remainder of the manuscript. -/
theorem manuscript_four_party_counterexample_haar
    (hHaar : ∀ {J : Type} [Fintype J] [Nonempty J] (f : J → Vec → ℝ)
      (hf : ∀ i v, dot v v = 1 → 0 ≤ f i v ∧ f i v ≤ 1) (K : ℝ),
      (positiveTestSystem f hf).Regular K →
      (positiveTestSystem f hf).HaarMeasureEncodingDecay
        (PrivateHaar.haarSphereMean (positiveTestSystem f hf))) :
    ∃ d : ℕ, 2 ≤ d ∧ ∃ V : Encoder (triple d),
      Genuine (encoded V) ∧ POVMLocal V ∧ FrameLocal V := by
  classical
  let κ : ℕ := 10000
  let C := (Fintype.card (Sphere.Tag κ) : ℝ)
  have hC : 0 < C := by dsimp [C]; positivity
  let r := min (1/1000 : ℝ) (1/(10000*(7+8*C)))
  have hr : 0 < r := lt_min (by norm_num) (by positivity)
  have hr₁ : r ≤ 1/1000 := min_le_left _ _
  have hr₂ : (7+8*C)*(24*r) ≤ 1/128 := by
    have h := (le_div_iff₀ (show 0 < 10000*(7+8*C) by positivity)).mp (min_le_right (1/1000 : ℝ) (1/(10000*(7+8*C))))
    calc
      _ = (r*(10000*(7+8*C)))*(24/10000) := by ring
      _ ≤ 1*(24/10000) := mul_le_mul_of_nonneg_right h (by norm_num)
      _ ≤ _ := by norm_num
  let a := r^2/40
  have ha : 0 < a := by dsimp [a]; positivity
  have haR : 40*a = r^2 := by dsimp [a]; ring
  have haDisk : 80*a + 26/(κ:ℝ)^2 ≤ 1/40000 := by
    dsimp [a,κ]
    norm_num
    nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hr₁)]
  obtain ⟨P⟩ := Sphere.packing ha
  let _ : Nonempty P.points := P.nonempty.to_subtype
  let S := BroadCap.windows P ha
  let f := S.f
  have hF (i : P.points) (v : Sphere) : f i v.val ∈ Set.Icc (0:ℝ) 1 :=
    ⟨S.nonneg i _ v.property, (Finset.single_le_sum
      (f := fun j => f j v.val) (fun j _ => S.nonneg j _ v.property) (Finset.mem_univ i)).trans_eq
        (S.total _ v.property)⟩
  obtain ⟨z,hz,hA⟩ := symmetric_broad_cap_anchors P ha
  obtain ⟨ρ,hρ,hInv⟩ := calibrated_overlaps S.edge f z hF hA
  let ρ' : P.points → P.points → ℝ := fun _ _ => ρ
  let tests := capTest f z ρ'
  obtain ⟨L,hL,hReg⟩ := BroadCap.regular P ha
  have hLip (i : P.points) : CapLip (f i) (Real.sqrt L) :=
    capLip_of_squared _ _ (by linarith) (fun x y => hReg i x.val y.val x.property y.property)
  have hR (_ _ : P.points) : 0 < ρ := hρ
  obtain ⟨K₁,hK₁,hT₁⟩ := capTest_lip f z ρ' hF hR (Real.sqrt L) (Real.sqrt_nonneg _) hLip
  obtain ⟨T⟩ := positive_targets_haar tests (capTest_range f z ρ' hF hR) K₁ hK₁ hT₁
    (hHaar tests (capTest_range f z ρ' hF hR))
  have hTL := capTest_lip_point f z ρ' hF hR (Real.sqrt L) (Real.sqrt_nonneg _) hLip
  obtain ⟨K,η,hK,hη,hI⟩ := hInv T hTL
  let w : P.points → ℝ := fun i => T.μ (.inl (i,0))
  let m := capTest_firstMoment T
  have hw (i : P.points) : 0 < w i := by
    obtain ⟨J,hJ,hT⟩ := hTL (.inl (i,0))
    apply T.positive_at (.inl (i,0)) i.val _ J hJ hT
    change 0 < (BroadCap.windows P ha).f i i.val.val
    apply (BroadCap.support_strict P ha i i.val).2
    rw [Sphere.refl]
    positivity
  have hw₁ : ∑ i, w i = 1 := capTest_mass T S.total
  have hm := capTest_moments T S.total hw
  let D := fun i : P.points => (adjacent_disks i.val).some
  have hdisk := BroadCap.disk_mass_of_lower P ha (capTest_lower T S rfl) κ (by norm_num [κ]) haDisk D
  let support : P.points → Vec → Prop := fun i v => distSq i.val.val v ≤ r^2
  have hS (i : P.points) (v : Vec) (hv : dot v v = 1) (hn : f i v ≠ 0) : support i v := by
    change square i.val ⟨v,hv⟩ ≤ r^2
    rw [← haR]
    exact ((BroadCap.support_strict P ha i ⟨v,hv⟩).1
      (lt_of_le_of_ne (S.nonneg i v hv) hn.symm)).le
  let g := reservedBump f z ρ'
  obtain ⟨tree⟩ := overlap_tree S.edge S.root S.connected
  obtain ⟨ε,hε,hCorrect⟩ := measured_cap_moment_coupling tree.edge S.root f g support
    tree.symmetric tree.connected S.total hS (fun i j => reservedBump_symmetric f z ρ' hz (fun _ _ => rfl) i j)
    (fun i j k v hv => reservedBump_nonneg f z ρ' v (fun l => S.nonneg l v hv) i j k)
    (fun i v hv => reservedBump_fits f z ρ' ⟨v,hv⟩ (fun l => S.nonneg l v hv) hR i)
    w m hw hw₁ hm K hK
  let ξ := min η (ε/4)
  have hξ : 0 < ξ := lt_min hη (by positivity)
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp (T.accurate ξ hξ)
  let n := 2*(n₀+1)
  have hn : n₀ ≤ n := by dsimp [n]; omega
  have hn₂ : 2 ≤ n^2 := by
    have h : 2 ≤ n := by dsimp [n]; omega
    nlinarith
  obtain ⟨V,U,hU,hVU,hClose⟩ := hn₀ n hn (by simp [n])
  obtain ⟨W,hWU,hG⟩ := dense_genuine (d := triple (n^2)) (fun _ => hn₂) U hU V hVU
  have hCaps : HasCommonCaps W w (fun i => i.val) m r := by
    intro B _ N
    let E := transposeBloch (compress W (productFrame N))
    have hE (l) : |signedAverage E (tests l)-T.μ l| < ξ := hClose W hWU B N l
    have hMatrix := hI _ E (fun l => (hE l).trans_le (min_le_left _ _))
    refine hCorrect _ E (fun i j _ he => (hMatrix i j (tree.subset S.symm i j he)).1)
      (fun i j k _ he => (hMatrix i j (tree.subset S.symm i j he)).2 k) ?_
    intro i k
    refine Fin.cases ?_ (fun j => ?_) k
    · rw [Fin.cases_zero,massMoment_zero]
      have h := hE (.inl (i,0))
      change |(∑ b, measuredCap E f i b)-w i| < ξ at h
      rw [abs_sub_comm]
      exact h.trans_le ((min_le_right _ _).trans (by linarith))
    · rw [Fin.cases_succ,massMoment_succ]
      change |w i * ((2*T.μ (.inl (i,j.succ))-w i)/w i)-_| < ε
      rw [mul_div_cancel₀ _ (hw i).ne']
      have hMoment : ∑ b, measuredCap E f i b * E.t b j =
          2*signedAverage E (tests (.inl (i,j.succ))) - signedAverage E (tests (.inl (i,0))) := by
        symm
        simp only [signedAverage,Finset.mul_sum,← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun b _ => by
          change 2*(E.p b*(f i (E.t b)*((1+E.t b j)/2)))-E.p b*f i (E.t b) =
            (E.p b*f i (E.t b))*E.t b j
          ring)
      rw [hMoment,abs_lt]
      obtain ⟨h₁,h₂⟩ := abs_lt.mp (hE (.inl (i,j.succ)))
      obtain ⟨h₃,h₄⟩ := abs_lt.mp (hE (.inl (i,0)))
      change -(ξ) < signedAverage E (tests (.inl (i,0))) - w i at h₃
      change signedAverage E (tests (.inl (i,0))) - w i < ξ at h₄
      constructor <;> linarith [min_le_right η (ε/4),h₁,h₂,h₃,h₄]
  have hFinal := hCaps.frame D (fun i => (hw i).le) hw₁ hr.le C hC hdisk hr₂
  exact ⟨n^2,hn₂,W,hG,hFinal.povm,hFinal⟩

end
end SingleCopyGisin.Svetlichny.PrivateFourParty
