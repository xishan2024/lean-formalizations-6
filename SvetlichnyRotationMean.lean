module

public import SvetlichnySigns

@[expose] public section

namespace SingleCopyGisin.Svetlichny
open scoped BigOperators
noncomputable section

theorem Distribution.abs_center {A : Type} [Fintype A] (P : Distribution A)
    (f g h : A → ℝ) (he : ∀ a, |f a-g a| ≤ h a) :
    |P.mean f-P.mean g| ≤ P.mean h := by
  rw [← P.mean_sub]
  exact (P.mean_abs _).trans (P.mono he)

namespace Rotation
variable {R : Type} [Fintype R] {S : R → Vec → Prop} {L δ η : ℝ}
variable (F : Tests S) (P : Packing D δ)

theorem act_moment (u : Pair) (v : Ray 2) (i : R) :
    moment (F.f i) (act u v.val) = energy u/2 * response F i (mul (ray u) v) := by
  have he : act u v.val = fun j => (Real.sqrt (energy u) : ℂ) * (mul (ray u) v).val j := by
    funext j
    fin_cases j <;> simp [mul,act,mul_add,mul_sub,← mul_assoc,recover]
  rw [he,moment_scale,Real.sq_sqrt (energy_nonneg _),moment,(mul (ray u) v).property]
  unfold response
  push_cast
  ring

theorem averaged_moment (hr : F.Regular L) (hδ : 0 < δ) (hη : 0 ≤ η)
    (hb : 4*L*δ ≤ η^2) (u : Pair) (i : R) :
    let _ : Nonempty P.points := P.nonempty.to_subtype
    |(Distribution.uniform P.points).mean (fun x => moment (F.f i) (act u x.val.val)) -
      average F P i * (energy u/2)| ≤ η * (energy u/2) := by
  let _ : Nonempty P.points := P.nonempty.to_subtype
  have h := invariant F hr P hδ hη hb i _ (left (ray u))
  simp_rw [act_moment]
  rw [Distribution.mean_mul,mul_comm (energy u/2),← sub_mul,abs_mul,
    abs_of_nonneg (div_nonneg (energy_nonneg u) (by norm_num : (0:ℝ) ≤ 2))]
  exact mul_le_mul_of_nonneg_right h (div_nonneg (energy_nonneg _) (by norm_num))

variable {d m n : ℕ} [NeZero d] [NeZero m] [NeZero n]
variable (e : Word (triple d) ≃ Fin m × Fin 2)

def center (x : Fin m → Ray 2) (v : Ray 2) := encode e fun i => mul (x i) v

omit [NeZero d] [NeZero m] in
include e in
theorem size : (d:ℝ)^3 = 2*m := by
  have h := Fintype.card_congr e
  simp [Word,triple] at h
  exact_mod_cast h.trans (Nat.mul_comm m 2)

omit [NeZero d] in
theorem rotated_score (hr : F.Regular L) (hδ : 0 < δ) (hη : 0 ≤ η)
    (hb : 4*L*δ ≤ η^2) (i : R) (u : Fin 3 → Ray d) :
    let _ : Nonempty P.points := P.nonempty.to_subtype
    let Q := (Distribution.uniform (P.points × Bool)).sample m
    |Q.mean (fun s => (Distribution.uniform P.points).mean fun v =>
        score (center e (fun j => signs Subtype.val (s j)) v) (F.f i) u) - average F P i| ≤ η := by
  let _ : Nonempty P.points := P.nonempty.to_subtype
  let Q := (Distribution.uniform (P.points × Bool)).sample m
  let g := fun s => (d:ℝ)^3/2 * energy (projectRay (random e (fun x : P.points => x.val) s) u)
  have hg : Q.mean g = 1 := by
    unfold g
    rw [Distribution.mean_mul,mean_energy,size e]
    have hm : (m:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
    field_simp
  have ha (c : ℝ) : Q.mean (fun s => c*g s) = c := by rw [Distribution.mean_mul,hg,mul_one]
  rw [← ha (average F P i),← ha η]
  apply Distribution.abs_center
  intro s
  let z := projectRay (random e (fun x : P.points => x.val) s) u
  have hh := averaged_moment F P hr hδ hη hb z i
  simp only [score,center,rotate_projection]
  rw [Distribution.mean_mul]
  change |(d:ℝ)^3*_ - average F P i*((d:ℝ)^3/2*energy z)| ≤ η*((d:ℝ)^3/2*energy z)
  have h := mul_le_mul_of_nonneg_left hh (show 0 ≤ (d:ℝ)^3 by positivity)
  rw [← abs_of_nonneg (show 0 ≤ (d:ℝ)^3 by positivity),← abs_mul] at h
  convert h using 1
  · congr 1
    unfold z random
    ring
  · rw [abs_of_nonneg (show 0 ≤ (d:ℝ)^3 by positivity)]
    ring

end Rotation
end
end SingleCopyGisin.Svetlichny
