module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace SingleCopyGisin.GHZ
open scoped BigOperators
variable {I : Type} [DecidableEq I] [Fintype I]

noncomputable def amp (a b : ℂ) (z : I → Fin 2) : ℂ :=
  (if z = (fun _ => 0) then a else 0) + (if z = (fun _ => 1) then b else 0)

def outside (a b : I) : Finset I := Finset.univ.erase a |>.erase b

noncomputable def contractedPair (a b : I) (α β : ℂ) (x : Fin 2 → ℂ)
    (p q : Fin 2) : ℂ :=
  ∑ z : I → Fin 2, if z a = p ∧ z b = q then
    (∏ i ∈ outside a b, star (x (z i))) * amp α β z else 0

theorem contractedPair_eq (a b : I) (α β : ℂ) (x : Fin 2 → ℂ) (p q : Fin 2) :
    contractedPair a b α β x p q =
      (if p = 0 ∧ q = 0 then star (x 0) ^ (outside a b).card * α else 0) +
      (if p = 1 ∧ q = 1 then star (x 1) ^ (outside a b).card * β else 0) := by
  classical
  unfold contractedPair amp
  simp only [mul_add]
  have distribute (z : I → Fin 2) (v w : ℂ) :
      (if z a = p ∧ z b = q then v+w else 0) =
      (if z a = p ∧ z b = q then v else 0) +
      (if z a = p ∧ z b = q then w else 0) := by split <;> simp
  simp_rw [distribute, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single (fun _ => 0)]
    · simp [Finset.prod_const, eq_comm]
    · intro z _ hz
      simp [hz]
    · simp
  · rw [Finset.sum_eq_single (fun _ => 1)]
    · simp [Finset.prod_const, eq_comm]
    · intro z _ hz
      simp [hz]
    · simp

theorem outside_card (a b : I) (hab : a ≠ b) :
    (outside a b).card = Fintype.card I - 2 := by
  unfold outside
  rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
  · omega
  · simpa using hab.symm

/-- Keeping the outcome x on the partner and summing the center's
computational outcomes gives the exact same probability on each edge. -/
theorem common_event_mass (a b : I) (α β : ℂ) (x : Fin 2 → ℂ)
    (hx : ‖x 0‖^2 + ‖x 1‖^2 = 1)
    (balanced : ‖star (x 0) ^ (outside a b).card * α‖^2 =
      ‖star (x 1) ^ (outside a b).card * β‖^2) :
    (∑ p : Fin 2, ‖∑ q : Fin 2, star (x q) * contractedPair a b α β x p q‖^2) =
        ‖star (x 0) ^ (outside a b).card * α‖^2 := by
  simp only [Fin.sum_univ_two, contractedPair_eq]
  norm_num
  simp only [norm_mul, norm_pow, norm_star, mul_pow] at balanced ⊢
  rw [← balanced, ← add_mul,hx,one_mul]

theorem sum_star_cut_charges {J : Type} [Fintype J] [DecidableEq J] {C : Type} [Fintype C]
    (covers : C → J) (hidden : C → ℝ)
    (bound : ∀ j, (∑ c : C, if covers c=j then hidden c else 0) ≤ δ) :
    (∑ c, hidden c) ≤ (Fintype.card J : ℝ) * δ := by
  classical
  calc
    _ = ∑ j : J, ∑ c : C, if covers c=j then hidden c else 0 := by
      rw [Finset.sum_comm]
      simp
    _ ≤ ∑ _j : J, δ := Finset.sum_le_sum fun j _ => bound j
    _ = _ := by simp

#print axioms contractedPair_eq
#print axioms common_event_mass

theorem balanced_ray_exists (m : ℕ) (hm : m ≠ 0) (α β : ℂ)
    (hα : α ≠ 0) (hβ : β ≠ 0) :
    ∃ x : Fin 2 → ℂ, ‖x 0‖^2 + ‖x 1‖^2 = 1 ∧
      ‖star (x 0)^m * α‖^2 = ‖star (x 1)^m * β‖^2 ∧
      0 < ‖star (x 0)^m * α‖^2 := by
  let r := ‖α‖ / ‖β‖
  have hα' := norm_pos_iff.mpr hα
  have hβ' := norm_pos_iff.mpr hβ
  have hr : 0 < r := div_pos hα' hβ'
  let t := r ^ ((m : ℝ)⁻¹)
  have ht : 0 < t := Real.rpow_pos_of_pos hr _
  have htm : t ^ m = r := Real.rpow_inv_natCast_pow hr.le hm
  let R := Real.sqrt (1+t^2)
  have hR : 0 < R := Real.sqrt_pos.2 (by positivity)
  have hR2 : R^2 = 1+t^2 := Real.sq_sqrt (by positivity)
  let x : Fin 2 → ℂ := fun i => if i = 0 then (R⁻¹ : ℝ) else (t / R : ℝ)
  have hx0 : ‖x 0‖ = R⁻¹ := by simp [x,abs_of_pos hR]
  have hx1 : ‖x 1‖ = t/R := by norm_num [x,abs_of_pos ht,abs_of_pos hR]
  refine ⟨x,?_ ,?_ ,?_⟩
  · rw [hx0,hx1, inv_pow, div_pow, hR2]
    field_simp
    <;> ring
  · simp only [norm_mul,norm_pow,norm_star,hx0,hx1,div_pow,inv_pow,htm]
    have h : (R^m)⁻¹ * ‖α‖ = (r / R^m) * ‖β‖ := by
      dsimp [r]
      field_simp
      <;> ring
    rw [h]
  · simp only [norm_mul,norm_pow,norm_star,hx0]
    positivity

#print axioms balanced_ray_exists


theorem star_common_balanced_event (hI : 3 ≤ Fintype.card I) (a : I)
    (α β : ℂ) (hα : α ≠ 0) (hβ : β ≠ 0) :
    ∃ (x : Fin 2 → ℂ) (q : ℝ), 0 < q ∧ ‖x 0‖^2 + ‖x 1‖^2 = 1 ∧
      ∀ b : I, a ≠ b →
        (∑ p : Fin 2, ‖∑ j : Fin 2, star (x j) * contractedPair a b α β x p j‖^2) = q ∧
        ‖contractedPair a b α β x 0 0‖^2 = q ∧
        ‖contractedPair a b α β x 1 1‖^2 = q := by
  let m := Fintype.card I - 2
  have hm : m ≠ 0 := by dsimp [m]; omega
  obtain ⟨x,hx,hbal,hq⟩ := balanced_ray_exists m hm α β hα hβ
  refine ⟨x, ‖star (x 0)^m*α‖^2, hq, hx, ?_⟩
  intro b hab
  have H : (outside a b).card = m := outside_card a b hab
  have E := common_event_mass a b α β x hx (by simpa only [H] using hbal)
  refine ⟨by simpa only [H] using E, ?_, ?_⟩
  · norm_num [contractedPair_eq,H]
  · simpa [contractedPair_eq,H] using hbal.symm

theorem star_charges_contradiction {J : Type} [Fintype J] [DecidableEq J]
    {C : Type} [Fintype C] (covers : C → J) {q A : ℝ} (hq : 0 < q)
    (H : ∀ N : ℕ, 0 < N → ∃ hidden : C → ℝ, (∑ c, hidden c) = q ∧
      ∀ j, (∑ c : C, if covers c=j then hidden c else 0) ≤ q*A/N) : False := by
  obtain ⟨N,hN⟩ := exists_nat_gt (max 0 ((Fintype.card J : ℝ)*A))
  have hNr : 0 < (N : ℝ) := (le_max_left _ _).trans_lt hN
  have hNn : 0 < N := by exact_mod_cast hNr
  obtain ⟨hidden,hsum,hb⟩ := H N hNn
  have bad := sum_star_cut_charges covers hidden hb
  rw [hsum] at bad
  have hcoef : (Fintype.card J : ℝ)*A < N := (le_max_right _ _).trans_lt hN
  have hs : (Fintype.card J : ℝ)*(q*A/N) < q := by
    rw [← mul_div_assoc, div_lt_iff₀ hNr]
    nlinarith [mul_lt_mul_of_pos_left hcoef hq]
  exact (not_lt_of_ge bad) hs

#print axioms star_common_balanced_event
#print axioms star_charges_contradiction

end SingleCopyGisin.GHZ

