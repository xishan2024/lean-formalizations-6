module

public import PrivateFourPartyCapBounds
public import PrivateFourPartyRemainder

@[expose] public section

namespace SingleCopyGisin.Svetlichny.PrivateFourParty
open scoped BigOperators Classical
open Sphere
noncomputable section
variable {X Y A B I : Type} [Fintype A] [Fintype B] [Fintype I]

/-- Choose caps inside a fixed alternative disk. Draw them proportionally
to their (setting-independent) weights, then draw the actual outcome. -/
def diskProportion (w : I → ℝ) (z : I → Sphere) (D : ∀ i, AdjacentDisks (z i))
    (i : I) (d : Bool) (j : I) : ℝ :=
  if (D i).disk d (z j) then w j / (∑ c, if (D i).disk d (z c) then w c else 0) else 0

def diskWeight (w : I → ℝ) (z : I → Sphere) (D : ∀ i, AdjacentDisks (z i))
    (i : I) (d : Bool) := ∑ j, if (D i).disk d (z j) then w j else 0

theorem diskProportion_nonneg (w : I → ℝ) (z : I → Sphere) (D : ∀ i, AdjacentDisks (z i))
    (hw : ∀ i, 0 ≤ w i) (h : ∀ i d, 0 < diskWeight w z D i d)
    (i : I) (d : Bool) (j : I) : 0 ≤ diskProportion w z D i d j := by
  unfold diskProportion
  split
  · exact div_nonneg (hw j) (h i d).le
  · rfl

theorem diskProportion_total (w : I → ℝ) (z : I → Sphere) (D : ∀ i, AdjacentDisks (z i))
    (h : ∀ i d, 0 < diskWeight w z D i d)
    (i : I) (d : Bool) : ∑ j, diskProportion w z D i d j = 1 := by
  have he (j : I) :
      diskProportion w z D i d j =
      (if (D i).disk d (z j) then w j else 0)/diskWeight w z D i d := by
    by_cases hd : (D i).disk d (z j) <;> simp [diskProportion,diskWeight,hd]
  simp_rw [he,← Finset.sum_div]
  exact div_self (h i d).ne'

theorem diskProportion_bound (w : I → ℝ) (z : I → Sphere) (D : ∀ i, AdjacentDisks (z i))
    (hw : ∀ j, 0 ≤ w j) (K : ℝ) (hK : 0 < K)
    (h : ∀ i d, 1 ≤ K*diskWeight w z D i d)
    (i : I) (d : Bool) (j : I) : diskProportion w z D i d j ≤ K*w j := by
  have hp : 0 < diskWeight w z D i d := pos_of_mul_pos_right (zero_lt_one.trans_le (h i d)) hK.le
  unfold diskProportion
  split
  · refine (div_le_iff₀ hp).2 ?_
    nlinarith [mul_nonneg (sub_nonneg.mpr (h i d)) (hw j)]
  · exact mul_nonneg hK.le (hw j)

private theorem inCone_scale (P : Table X Y A B) (h : InCone P) (c : ℝ) (hc : 0 ≤ c) :
    InCone (fun x y a b => c*P x y a b) := by
  obtain ⟨L⟩ := h
  refine cone_of_sum (fun j => c*L.w j) (fun j => mul_nonneg hc (L.nonneg j)) L.F L.G ?_
  intro x y a b
  rw [L.eqn,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Complete exact locality of the new routed protocol for a finite
experiment once cap weights, common cap means, common disks, and narrow
window data have been obtained. This uses the A4/A5 protocol, not the
earlier transport-based local model. -/
theorem cap_network_locality [Fintype Y] (M : X → Ensemble A)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1)
    (z : I → Sphere) (m : I → Vec) (W : I → SignedWindow) (D : ∀ i, AdjacentDisks (z i))
    (Q : I → Response Y B) (v : I → Y → B → Sphere)
    (hm : ∀ i y, capMean (Q i) (fun y b => (v i y b).val) y = m i)
    (hWz : ∀ i, (W i).covers (z i).val) (hWv : ∀ i y b, (W i).covers (v i y b).val)
    (K η : ℝ) (hK : 0 < K) (hη : 0 ≤ η)
    (hDisk : ∀ i d, 1 ≤ K*diskWeight w z D i d)
    (hW : ∀ i, axisWidth (W i) ≤ η)
    (hsmall : (7+8*K)*η ≤ 1/128) (x₀ : X) (y₀ : Y) :
    Local (fun x y a b => ∑ i, w i*(Q i).prob y b *
      ((M x).p a * kernel ((M x).t a) (v i y b).val)) := by
  classical
  let Rsp := fun i => capSafeResponse M (z i).val (z i).property
  let sel := fun i x a => (D i).chooseFar ((M x).t a)
  let α := diskProportion w z D
  have hDiscPos (i : I) (d : Bool) : 0 < diskWeight w z D i d :=
    pos_of_mul_pos_right (zero_lt_one.trans_le (hDisk i d)) hK.le
  have hα (i d j) : 0 ≤ α i d j := diskProportion_nonneg w z D hw hDiscPos i d j
  have hαsum (i d) : ∑ j, α i d j = 1 := diskProportion_total w z D hDiscPos i d
  have hαbound (i d j) : α i d j ≤ K*w j := diskProportion_bound w z D hw K hK hDisk i d j
  let U : I → Bool → Response Y B := fun i d =>
    ⟨fun y b => ∑ j, α i d j * (Q j).prob y b,
      fun y b => Finset.sum_nonneg fun j _ => mul_nonneg (hα i d j) ((Q j).nonneg y b),
      fun y => by
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum,(Q _).total,mul_one,hαsum]⟩
  let C i := capPrimary M (Rsp i) (W i) (z i).val
  let H i d := capAlternative M (Rsp i) (sel i) d (W i) (z i).val (m i)
  let L i : Table X Y A B := capRouted M (Rsp i) (Q i) (U i) (sel i) (W i)
    (fun y b => (v i y b).val)
  let state : Table X Y A B :=
    fun x y a b => ∑ i, w i*(Q i).prob y b * ((M x).p a * kernel ((M x).t a) (v i y b).val)
  let Layer : Table X Y A B := ∑ i, fun x y a b => w i*L i x y a b
  have hL : InCone Layer := cone_sum _ _ fun i _ => inCone_scale _ (capRouted_cone M (Rsp i)
    (Q i) (U i) (sel i) (W i) _ (z i).val (hWz i)) (w i) (hw i)
  let incoming (j : I) (x : X) (a : A) := ∑ i, ∑ d : Bool, w i*α i d j*H i d x a
  let R (j : I) (x : X) (a : A) := w j*C j x a - incoming j x a
  let wR (j : I) := w j*(1-2*axisWidth (W j)) -
    ∑ i, ∑ d : Bool, w i*α i d j*axisWidth (W i)
  have hsum (j : I) (x : X) : ∑ a, R j x a = wR j := by
    simp only [R,incoming,wR,C,H,Finset.sum_sub_distrib,← Finset.mul_sum,capPrimary_total]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,capAlternative_total]
  have hH (i : I) (d : Bool) (x : X) (a : A) :=
    capAlternative_bounds M (Rsp i) (Q i) (sel i) d (W i) (fun y b => (v i y b).val)
      (z i).val (m i) (z i).property (fun y b => (v i y b).property) (hWz i)
      (hWv i) (hm i) x a y₀
  have hA (i : I) (x : X) (a : A) :
      (Rsp i).prob x a ≤ 3*(M x).p a :=
    capSafeResponse_bound M (z i).val (z i).property x a
  have hWeightNN (i : I) : 0 ≤ axisWidth (W i) :=
    Finset.sum_nonneg fun e _ => mul_nonneg (by norm_num)
      (sub_nonneg.mpr (axis_width _ (z i).val (hWz i) e))
  have hR (j : I) (x : X) (a : A) : 0 ≤ R j x a := by
    let t : Sphere := ⟨(M x).t a,(M x).unit a⟩
    let p := (M x).p a
    have ha : 0 ≤ p := (M x).nonneg a
    have hc := (W j).amplitude_bounds t (z j) (hWz j)
    have hCsum : 0 ≤ ∑ c, (M x).p c * (W j).amplitude ((M x).t c) (z j).val :=
      Finset.sum_nonneg fun c _ => mul_nonneg ((M x).nonneg c)
        (((W j).amplitude_bounds ⟨(M x).t c,(M x).unit c⟩ (z j) (hWz j)).1)
    by_cases hs : kernel t.val (z j).val < 1/128
    · have hD : (Rsp j).prob x a = 0 := by
        by_contra hn
        have h := capSafeResponse_support M (z j).val (z j).property x a hn
        change kernel ((M x).t a) (z j).val < 1/128 at hs
        linarith
      have hIn : incoming j x a = 0 := by
        unfold incoming
        apply Finset.sum_eq_zero
        intro i _
        apply Finset.sum_eq_zero
        intro d _
        by_cases h : (D i).disk d (z j)
        · have hn : sel i x a ≠ d := by
            intro he
            exact (not_le_of_gt hs) ((D i).chooseFar_disk_bound t d he.symm (z j) h)
          have hD' : (Rsp i).prob x a = 0 := by
            by_contra hD'
            have hh := capSafeResponse_support M (z i).val (z i).property x a hD'
            have hh' := (D i).completion_disk_bound t d (z j) h hh
            linarith
          exact by dsimp [H]; rw [(hH i d x a).2.2 hn hD',mul_zero]
        · simp [α,diskProportion,h]
      change 0 ≤ w j * capPrimary M (Rsp j) (W j) (z j).val x a - incoming j x a
      rw [hIn,sub_zero]
      unfold capPrimary
      rw [hD,zero_mul,sub_zero]
      exact mul_nonneg (hw j) (mul_nonneg ha (sub_nonneg.mpr hc.2.1))
    · have hMain := hc.2.2.trans (hW j)
      have hCtr : C j x a ≥ p*(kernel t.val (z j).val - 7*η) := by
        have hAux : (Rsp j).prob x a *
            (2*axisWidth (W j) - ∑ c, (M x).p c * (W j).amplitude ((M x).t c) (z j).val)
            ≤ 6*p*η := by
          have hh := mul_le_mul_of_nonneg_left
            (show 2*axisWidth (W j) - ∑ c, (M x).p c * (W j).amplitude ((M x).t c) (z j).val ≤ 2*η
              by linarith [hW j,hCsum]) ((Rsp j).nonneg x a)
          nlinarith [mul_le_mul_of_nonneg_right (hA j x a) hη]
        change (M x).p a * (kernel t.val (z j).val - (W j).amplitude t.val (z j).val) -
          (Rsp j).prob x a *
            (2*axisWidth (W j) - ∑ c, (M x).p c * (W j).amplitude ((M x).t c) (z j).val)
            ≥ p*(kernel t.val (z j).val - 7*η)
        nlinarith [mul_le_mul_of_nonneg_left hMain ha]
      have hIn : incoming j x a ≤ 8*K*w j*p*η := by
        unfold incoming
        have hv (i : I) (d : Bool) : H i d x a ≤ 4*p*η := by
          have h₁ := (hH i d x a).2.1
          have h₂ := mul_le_mul_of_nonneg_left (hW i)
            (add_nonneg ha ((Rsp i).nonneg x a))
          have h₃ := mul_le_mul_of_nonneg_right (hA i x a) hη
          nlinarith
        calc
          _ ≤ ∑ i, ∑ d : Bool, w i*(K*w j)*(4*p*η) := by
            apply Finset.sum_le_sum
            intro i _
            apply Finset.sum_le_sum
            intro d _
            exact mul_le_mul (mul_le_mul_of_nonneg_left (hαbound i d j) (hw i))
              (hv i d) (hH i d x a).1 (mul_nonneg (hw i) (mul_nonneg hK.le (hw j)))
          _ = _ := by
            simp only [Fintype.sum_bool,← two_mul]
            have he (i : I) : 2*(w i*(K*w j)*(4*p*η)) = w i*(8*K*w j*p*η) := by ring
            simp_rw [he,← Finset.sum_mul,hw₁,one_mul]
      have hgap : p*(kernel t.val (z j).val - 7*η) ≥ 8*K*p*η := by
        have hr : (7+8*K)*η ≤ kernel t.val (z j).val := hsmall.trans (le_of_not_gt hs)
        nlinarith [mul_le_mul_of_nonneg_left hr ha]
      change 0 ≤ w j*C j x a - incoming j x a
      apply sub_nonneg.mpr
      exact hIn.trans (by calc
        _ = w j*(8*K*p*η) := by ring
        _ ≤ w j*(p*(kernel t.val (z j).val - 7*η)) := mul_le_mul_of_nonneg_left hgap (hw j)
        _ ≤ _ := mul_le_mul_of_nonneg_left hCtr (hw j))
  have hwR (i : I) : 0 ≤ wR i := by
    rw [← hsum i x₀]
    exact Finset.sum_nonneg fun a _ => hR i x₀ a
  have hTotal : ∑ a, ∑ b, state x₀ y₀ a b = 1 := by
    unfold state
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := Finset.univ (α := A)),← Finset.mul_sum,mean_kernel,mul_one]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,(Q _).total,mul_one,hw₁]
  refine local_of_cap_remainder state Layer Q R wR hL hR hwR hsum ?_ x₀ y₀ hTotal
  intro x y a b
  have hv' (i : I) :
      L i x y a b = (Q i).prob y b *
        ((M x).p a * kernel ((M x).t a) (v i y b).val - C i x a) +
         ∑ d : Bool, (U i d).prob y b * H i d x a :=
    capRouted_decompose M (Rsp i) (Q i) (U i) (sel i) (W i) _ (z i).val (m i)
      (z i).property (fun y b => (v i y b).property) (hWz i) (hWv i) (hm i) x y a b
  have hIn :
      ∑ i, w i * ∑ d : Bool, (U i d).prob y b * H i d x a =
        ∑ j, incoming j x a * (Q j).prob y b := by
    simp only [U,incoming,Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2
      ext i
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro d _
    ring

  simp only [state,Layer,Finset.sum_apply,hv',mul_add,mul_sub,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,hIn,R]
  have hs (i : I) : w i * ((Q i).prob y b * C i x a) = w i * C i x a * (Q i).prob y b := by ring
  simp only [hs,sub_mul,Finset.sum_sub_distrib,mul_assoc]
  linarith

end
end SingleCopyGisin.Svetlichny.PrivateFourParty
