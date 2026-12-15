module

public import SvetlichnyInvariant
public import SvetlichnyCovariance

@[expose] public section

namespace SingleCopyGisin.Svetlichny.Rotation
open scoped BigOperators Topology
open Filter
noncomputable section

variable {R : Type} [Fintype R] {S : R → Vec → Prop} {L δ ε t : ℝ}
variable {d m n : ℕ} [NeZero d] [NeZero m] [NeZero n]
variable (F : Tests S) (P : Packing D δ) (e : Word (triple d) ≃ Fin m × Fin 2)

theorem cube_bound (hr : F.Regular L) (i : R) {u : TripleSample d n} (hu : BoundedSample u)
    [DecidableEq (P.points × Bool)] (s r : Fin m → P.points × Bool) :
    (m:ℝ)*(empiricalScore (encode e (outcome P s)) (F.f i) u -
      empiricalScore (encode e (outcome P r)) (F.f i) u)^2 ≤ 2048*L*Cube.distance s r := by
  have h := F.empirical_lipschitz hr i hu (encode e (outcome P s)) (encode e (outcome P r))
  rw [gap_sum] at h
  have ha : (∑ j, 2 * D (outcome P s j) (outcome P r j)) ≤ 8*Cube.distance s r := by
    rw [Cube.distance,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    split
    · rename_i hj
      simp [outcome,hj,refl]
    linarith [D_le (outcome P s j) (outcome P r j)]
  apply (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ m)).trans
  rw [mul_left_comm,← mul_assoc (m:ℝ),mul_inv_cancel₀ (by exact_mod_cast NeZero.ne m),one_mul]
  have hl : 0 ≤ L := zero_le_one.trans hr.1
  linarith [mul_le_mul_of_nonneg_left ha hl]

theorem tail_bound (hr : F.Regular L) (hε : 0 < ε) (hδ : 0 < δ)
    (hb : 512*L*δ ≤ (ε/8)^2) (ht : 0 < t) (ht' : t ≤ 1)
    (htK : 2*t*(2048*L) ≤ (ε/2)^2) (i : R) (w : ℝ) (hw : |average F P i - w| ≤ ε/4)
    {u : TripleSample d n} (hu : BoundedSample u) :
    (law P m).prob (fun s =>
      ε < |empiricalScore (encode e (outcome P s)) (F.f i) u - w|) ≤
        2*Real.exp (-(t^2/2*(d:ℝ)^3)) := by
  classical
  let _ : Nonempty P.points := P.nonempty.to_subtype
  let Q := Distribution.uniform (P.points × Bool)
  let g := fun s => empiricalScore (encode e (outcome P s)) (F.f i) u
  have h : |(law P m).mean g - w| ≤ ε/2 :=
    (abs_sub_le _ (average F P i) _).trans
      ((add_le_add (empirical_center F P e hr hδ (by positivity) hb i hu) hw).trans_eq (by ring))
  have hL : 0 < 2048*L := by linarith [hr.1]
  have hh := Cube.tail Q g hL (by positivity : 0 < ε/2) (cube_bound F P e hr i hu) ht ht' htK
  rw [size e,show t^2/2*(2*m) = t^2*m by ring]
  refine le_trans ?_ hh
  unfold Distribution.prob
  apply Distribution.mono
  intro s
  change (if ε < |g s-w| then (1:ℝ) else 0) ≤
    if ε/2 < |g s - (law P m).mean g| then 1 else 0
  split_ifs <;> try norm_num
  linarith [abs_sub_le (g s) ((law P m).mean g) w]

def Limit (F : Tests S) (w : R → ℝ) :=
  ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ δ < η ∧
    ∃ P : Packing D δ, ∀ i, |average F P i - w i| < η

theorem square_layout (a : ℕ) (h : Even a) (hp : 0 < a) :
    ∃ m : ℕ, 0 < m ∧ Nonempty (Word (triple (a^2)) ≃ Fin m × Fin 2) := by
  have he : Even ((a^2)^3) := (h.pow_of_ne_zero (by decide)).pow_of_ne_zero (by decide)
  obtain ⟨m,hm⟩ := he
  have hh : 0 < (a^2)^3 := by positivity
  refine ⟨m,by omega,⟨Fintype.equivOfCardEq ?_⟩⟩
  simp [Word,triple,hm,← two_mul,mul_comm]

theorem accurate {w : R → ℝ} (hr : F.Regular L) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (hl : Limit F w) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ a : ℕ in atTop, Even a → ∃ V : Encoder (triple (a^2)), F.Accurate w V ε := by
  have hL : 0 < L := by linarith [hr.1]
  obtain ⟨r,hr₀,hr₁,ht⟩ := covariance_decay
  have htK : 0 < 2*(2048*L) := by positivity
  let t := min 1 (((ε/4)/2)^2 / (2*(2048*L)))
  have ht₀ : 0 < t := by unfold t; positivity
  have ht₁ : t ≤ 1 := min_le_left _ _
  have htk : 2*t*(2048*L) ≤ ((ε/4)/2)^2 := by
    have hh := (le_div_iff₀ htK).mp (min_le_right 1 (((ε/4)/2)^2 / (2*(2048*L))))
    unfold t
    linarith
  obtain ⟨δ,hδ,hb,P,hp⟩ := hl (min ((ε/4)/4) (((ε/4)/8)^2/(512*L))) (by positivity)
  have hd := (le_div_iff₀ (by positivity : 0 < 512*L)).mp (hb.le.trans (min_le_right _ _))
  have he : 0 < ε/4 := by positivity
  filter_upwards [eventually_gt_atTop 0,ht,mesh_rate L he,
    sample_rate hr₀ hr₁ hε,entropy_rate (Fintype.card R)
      (by positivity : 0 < t^2/2)] with a ha ht hm hs hn
  intro h
  let _ : NeZero a := ⟨ha.ne'⟩
  obtain ⟨m,hm',⟨e⟩⟩ := square_layout a h ha
  let _ : NeZero m := ⟨hm'.ne'⟩
  exact F.concentration hr hw ht (pow_pos ha 10) he.le he.le hm (law P m)
    (fun s => encode e (outcome P s)) (by positivity)
    (fun _ hu i => tail_bound F P e hr he hδ (by linarith) ht₀ ht₁ htk i _
      ((hp i).le.trans (min_le_left _ _)) hu) hn hs

end
end SingleCopyGisin.Svetlichny.Rotation
