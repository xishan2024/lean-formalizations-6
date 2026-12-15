module

public import SvetlichnyRotationMean

@[expose] public section

namespace SingleCopyGisin.Svetlichny.Rotation
open scoped BigOperators
noncomputable section

variable {R : Type} [Fintype R] {S : R → Vec → Prop} {L δ η : ℝ}
variable (F : Tests S) (P : Packing D δ)
variable {d m n : ℕ} [NeZero d] [NeZero m] [NeZero n]
variable (e : Word (triple d) ≃ Fin m × Fin 2)

def outcome (s : Fin m → P.points × Bool) : Fin m → Ray 2 := fun i => signs Subtype.val (s i)
def law (P : Packing D δ) (m : ℕ) :=
  let _ : Nonempty P.points := P.nonempty.to_subtype
  (Distribution.uniform (P.points × Bool)).sample m

omit [NeZero d] in
theorem translate (hδ : 0 < δ) (v : Ray 2) :
    ∃ σ : Equiv.Perm (Fin m → P.points × Bool), ∀ s,
      (∑ z, gap ((center e (outcome P s) v).row z) ((encode e (outcome P (σ s))).row z)) ≤
        2*δ := by
  obtain ⟨π,hπ⟩ := P.permute symm refl hδ _ (right v)
  let σ := Equiv.piCongrRight (fun _ : Fin m => π.prodCongr (Equiv.refl Bool))
  refine ⟨σ,fun s => ?_⟩
  rw [center,gap_sum]
  have h (i) : D (mul (outcome P s i) v) (outcome P (σ s) i) ≤ δ := by
    rw [outcome,outcome,sign_right]
    change D (signs _ (s i)) (signs (fun a : P.points => (π a).val) (s i)) ≤ _
    rw [sign_distance]
    exact (hπ (s i).1).le
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => mul_le_mul_of_nonneg_left
    (h i) (show (0:ℝ) ≤ 2 by norm_num))
  apply (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (m:ℝ)⁻¹)).trans_eq
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,
    inv_mul_cancel₀ (by exact_mod_cast NeZero.ne m),one_mul]

omit [NeZero m] in
theorem permuted (σ : Equiv.Perm (Fin m → P.points × Bool))
    (g : (Fin m → P.points × Bool) → ℝ) :
    (law P m).mean (fun s => g (σ s)) = (law P m).mean g := by
  exact Equiv.sum_comp σ (fun s => (law P m).p s * g s)

theorem empirical_center (hr : F.Regular L) (hδ : 0 < δ) (hη : 0 ≤ η)
    (hb : 512*L*δ ≤ η^2) (i : R) {u : TripleSample d n} (hu : BoundedSample u) :
    |(law P m).mean (fun s => empiricalScore (encode e (outcome P s)) (F.f i) u) -
      average F P i| ≤ 2*η := by
  let _ : Nonempty P.points := P.nonempty.to_subtype
  let Q := Distribution.uniform P.points
  let H := fun s (v : P.points) => empiricalScore (center e (outcome P s) v) (F.f i) u
  let g := fun s => empiricalScore (encode e (outcome P s)) (F.f i) u
  have hl : 0 ≤ L := zero_le_one.trans hr.1
  have h (v : P.points) : |(law P m).mean (fun s => H s v) - (law P m).mean g| ≤ η := by
    obtain ⟨σ,hσ⟩ := translate P e hδ v
    rw [← permuted P σ g]
    apply Distribution.mean_lipschitz
    intro s
    apply abs_le_of_sq_le_sq _ hη
    exact (F.empirical_lipschitz hr i hu _ _).trans
      ((mul_le_mul_of_nonneg_left (hσ s) (by positivity : 0 ≤ 256*L)).trans
        (by linarith))
  have ha : |(law P m).mean (fun s => Q.mean (H s)) - (law P m).mean g| ≤ η := by
    rw [Distribution.exchange,← Q.mean_const ((law P m).mean g)]
    exact Q.mean_lipschitz h
  have hx : |(law P m).mean (fun s => Q.mean (H s)) - average F P i| ≤ η := by
    let T := Distribution.uniform (Fin 3 → Fin n)
    let f := fun s (v : P.points) x =>
      score (center e (outcome P s) v) (F.f i) (Distribution.select u x)
    have he (s) : Q.mean (H s) = T.mean (fun x => Q.mean (fun v => f s v x)) :=
      Q.exchange T (f s)
    simp_rw [he]
    rw [Distribution.exchange (law P m) T (fun s x => Q.mean fun v => f s v x),
      ← T.mean_const (average F P i)]
    exact T.mean_lipschitz (fun x => rotated_score F P e hr hδ hη (by nlinarith) i _)
  change |(law P m).mean g - _| ≤ _
  rw [two_mul]
  apply (abs_sub_le _ ((law P m).mean fun s => Q.mean (H s)) _).trans
  exact add_le_add (by rw [abs_sub_comm]; exact ha) hx

end
end SingleCopyGisin.Svetlichny.Rotation
