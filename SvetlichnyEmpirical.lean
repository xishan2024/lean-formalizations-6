module

public import SvetlichnyTensorBound
public import SvetlichnyProductTail

@[expose] public section

namespace SingleCopyGisin.Svetlichny
open scoped BigOperators
noncomputable section

theorem Distribution.cauchy {A : Type} [Fintype A] (P : Distribution A)
    (r f g : A → ℝ) (hf : ∀ a, 0 ≤ f a) (hg : ∀ a, 0 ≤ g a)
    (hr : ∀ a, r a ^ 2 ≤ f a * g a) :
    (P.mean r)^2 ≤ P.mean f * P.mean g := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun a _ => mul_nonneg (P.nonneg a) (hf a)
  · exact fun a _ => mul_nonneg (P.nonneg a) (hg a)
  intro a _
  rw [mul_pow,mul_mul_mul_comm (P.p a) (f a),← pow_two]
  exact mul_le_mul_of_nonneg_left (hr a) (sq_nonneg _)

variable {d n : ℕ} [NeZero d] [NeZero n] {s : TripleSample d n}
variable {R : Type} [Fintype R] {S : R → Vec → Prop} {L : ℝ}

theorem Tests.empirical_lipschitz (F : Tests S) (hr : F.Regular L) (i : R)
    (hs : BoundedSample s) (V W : Encoder (triple d)) :
    (empiricalScore V (F.f i) s - empiricalScore W (F.f i) s)^2 ≤
      256*L*∑ z, gap (V.row z) (W.row z) := by
  let P := Distribution.uniform (Fin 3 → Fin n)
  let u := fun x => projectRay V (Distribution.select s x)
  let v := fun x => projectRay W (Distribution.select s x)
  let m := fun x => moment (F.f i) (u x)
  let p := fun x => moment (F.f i) (v x)
  let f := fun x => L*(energy (u x)+energy (v x))
  let g := fun x => gap (u x) (v x)
  have hl : 0 ≤ L := zero_le_one.trans hr.1
  have hf (x) : 0 ≤ f x := mul_nonneg hl (add_nonneg (energy_nonneg _) (energy_nonneg _))
  have hg (x) : 0 ≤ g x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hh := P.cauchy (fun x => m x - p x) f g hf hg
    (fun x => F.moment_bound hr i (u x) (v x))
  have h₁ : P.mean f ≤ L*(16/(d:ℝ)^3+16/(d:ℝ)^3) := by
    unfold f
    rw [Distribution.mean_mul,Distribution.mean_add]
    exact mul_le_mul_of_nonneg_left (add_le_add (hs.projection V) (hs.projection W)) hl
  have h₂ : P.mean g ≤ 8/(d:ℝ)^3 * ∑ z, gap (V.row z) (W.row z) := hs.difference V W
  have hn : 0 ≤ P.mean g := Finset.sum_nonneg fun x _ => mul_nonneg (P.nonneg x) (hg x)
  have hu := hh.trans (mul_le_mul h₁ h₂ hn (by positivity))
  change (P.mean (fun x => (d:ℝ)^3 * m x) - P.mean (fun x => (d:ℝ)^3 * p x))^2 ≤ _
  rw [Distribution.mean_mul,Distribution.mean_mul,← mul_sub,← Distribution.mean_sub,mul_pow]
  refine (mul_le_mul_of_nonneg_left hu (sq_nonneg _)).trans_eq ?_
  have hd : (d:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  field_simp [hd]
  ring

end
end SingleCopyGisin.Svetlichny
