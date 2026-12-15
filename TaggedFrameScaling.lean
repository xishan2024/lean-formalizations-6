module

public import RayPatchAssembly

@[expose] public section

namespace SingleCopyGisin
open scoped BigOperators Matrix
variable {n : ℕ}

theorem taggedFrame_equiv_ray_scale {a b : Fin n} (hab : a ≠ b)
    (x y : OutsideSettings a b) (z : OutsideBras a b)
    (hx : RealizesOutside x z) (hy : RealizesOutside y z) (ψ : QubitState n) :
    ∃ phase : ℂ, phase ≠ 0 ∧ ∀ U V s t,
      (taggedFrame a b hab x).pairAmplitude ψ U V s t =
        phase * (taggedFrame a b hab y).pairAmplitude ψ U V s t := by
  classical
  choose c hc hC using hx
  choose d hd hD using hy
  let ratio (i : OutsideQubits a b) := c i / d i
  let scalar := ∏ i, ratio i
  have hn : scalar ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => div_ne_zero (hc i) (hd i))
  let F := taggedFrame a b hab x
  let G := taggedFrame a b hab y
  have spect (i : OutsideQubits a b) (t : Fin 2) :
      F.spectatorBras i t = ratio i * G.spectatorBras i t := by
    change star ((F.input i.val).coef t 1) = ratio i * star ((G.input i.val).coef t 1)
    rw [taggedFrame_outside_input hab x i, taggedFrame_outside_input hab y i,hC,hD]
    dsimp [ratio]
    field_simp [hd i] <;> ring
  have hSpect (q : Fin n → Fin 2) : F.spectatorProd q = scalar * G.spectatorProd q := by
    rw [F.spectatorProd_eq,G.spectatorProd_eq]
    change (∏ i : OutsideQubits a b, F.spectatorBras i (q i.val)) =
      (∏ i : OutsideQubits a b, ratio i) * ∏ i : OutsideQubits a b, G.spectatorBras i (q i.val)
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => spect i (q i.val)
  refine ⟨scalar,hn,fun U V s t => ?_⟩
  change F.pairAmplitude ψ U V s t = scalar * G.pairAmplitude ψ U V s t
  unfold PairFrame.pairAmplitude
  simp_rw [F.prod_coeff_split,G.prod_coeff_split,hSpect,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change star (U.coef (j a) s) * star (V.coef (j b) t) * (scalar * G.spectatorProd j) * ψ.amp j =
    scalar * (star (U.coef (j a) s) * star (V.coef (j b) t) * G.spectatorProd j * ψ.amp j)
  ring

theorem taggedFrame_det_ne_zero_iff {a b : Fin n} (hab : a ≠ b)
    (x y : OutsideSettings a b) (z : OutsideBras a b)
    (hx : RealizesOutside x z) (hy : RealizesOutside y z) (ψ : QubitState n) :
    (Matrix.of (fun i j => (taggedFrame a b hab x).pairAmplitude ψ
      (computationalBasis 2) (computationalBasis 2) i j)).det ≠ 0 ↔
    (Matrix.of (fun i j => (taggedFrame a b hab y).pairAmplitude ψ
      (computationalBasis 2) (computationalBasis 2) i j)).det ≠ 0 := by
  obtain ⟨c,hc,H⟩ := taggedFrame_equiv_ray_scale hab x y z hx hy ψ
  simp only [Matrix.det_fin_two, Matrix.of_apply, H]
  let A := (taggedFrame a b hab y).pairAmplitude ψ (computationalBasis 2) (computationalBasis 2)
  change (c*A 0 0)*(c*A 1 1) - (c*A 0 1)*(c*A 1 0) ≠ 0 ↔
    A 0 0*A 1 1 - A 0 1*A 1 0 ≠ 0
  rw [show (c*A 0 0)*(c*A 1 1) - (c*A 0 1)*(c*A 1 0) =
    c^2*(A 0 0*A 1 1 - A 0 1*A 1 0) by ring]
  exact mul_ne_zero_iff_left (pow_ne_zero 2 hc)

theorem taggedFrame_reducedSecond_scale {a b : Fin n} (hab : a ≠ b)
    (x y : OutsideSettings a b) (z : OutsideBras a b)
    (hx : RealizesOutside x z) (hy : RealizesOutside y z) (ψ : QubitState n) :
    ∃ r : ℝ, 0 < r ∧ (taggedFrame a b hab x).reducedSecond ψ =
      (r : ℂ) • (taggedFrame a b hab y).reducedSecond ψ := by
  obtain ⟨c,hc,H⟩ := taggedFrame_equiv_ray_scale hab x y z hx hy ψ
  refine ⟨‖c‖^2,by positivity,?_⟩
  ext i j
  simp only [PairFrame.reducedSecond,Matrix.smul_apply,smul_eq_mul,H,star_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [← eq7_normsq_mul c]
  ring

end SingleCopyGisin

#print axioms SingleCopyGisin.taggedFrame_equiv_ray_scale
#print axioms SingleCopyGisin.taggedFrame_reducedSecond_scale
