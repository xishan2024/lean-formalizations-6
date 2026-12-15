module

public import SvetlichnyRays

@[expose] public section

namespace SingleCopyGisin.Svetlichny
open scoped BigOperators
noncomputable section

variable {A I R : Type} [Fintype A] [Fintype I] [Fintype R]
variable {B : I → Type} [∀ i, Fintype (B i)] {S : R → Vec → Prop}

namespace Distribution

def mean (P : Distribution A) (g : A → ℝ) := ∑ a, P.p a * g a

def independent [DecidableEq I] (P : ∀ i, Distribution (B i)) : Distribution (Config B) where
  p a := ∏ i, (P i).p (a i)
  nonneg a := Finset.prod_nonneg fun i _ => (P i).nonneg _
  total := by
    rw [← Fintype.prod_sum (fun i => (P i).p)]
    simp [fun i => (P i).total]

end Distribution

variable {d : ℕ}

def productRay (u : Fin 3 → Ray d) (z : Word (triple d)) := ∏ i, (u i).val (z i)

theorem productRay_unit (u : Fin 3 → Ray d) : energy (productRay u) = 1 := by
  simp only [energy,productRay,norm_prod,← Finset.prod_pow]
  rw [← Fintype.prod_sum (fun i (j : Fin d) => ‖(u i).val j‖^2)]
  exact Finset.prod_eq_one fun i _ => (u i).property

def projectRay (V : Encoder (triple d)) (u : Fin 3 → Ray d) (j : Fin 2) :=
  ∑ z, productRay u z * V.row z j

theorem projectRay_bound (V : Encoder (triple d)) (u : Fin 3 → Ray d) (j : Fin 2) :
    ‖projectRay V u j‖^2 ≤ 1 := by
  have ha := norm_sum_le Finset.univ (fun z => productRay u z * V.row z j)
  simp only [norm_mul] at ha
  have hb := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun z => ‖productRay u z‖)
    (fun z => ‖V.row z j‖)
  rw [show ∑ z, ‖productRay u z‖^2 = 1 from productRay_unit u,V.norm_col,one_mul] at hb
  exact (pow_le_pow_left₀ (norm_nonneg _) ha 2).trans hb

def score (V : Encoder (triple d)) (f : Vec → ℝ) (u : Fin 3 → Ray d) :=
  (d : ℝ)^3 * moment f (projectRay V u)

theorem Tests.score_range (F : Tests S) (V : Encoder (triple d)) (i : R) (u : Fin 3 → Ray d) :
    0 ≤ score V (F.f i) u ∧ score V (F.f i) u ≤ (d : ℝ)^3 := by
  have hu := spin_unit (projectRay V u)
  have he := energy_nonneg (projectRay V u)
  have h : energy (projectRay V u) ≤ 2 := by
    rw [energy,Fin.sum_univ_two]
    linarith [projectRay_bound V u 0,projectRay_bound V u 1]
  have hm : energy (projectRay V u)/2 * F.f i (spin (projectRay V u)) ≤ 1 :=
    (mul_le_of_le_one_right (by positivity) (F.bound i _ hu)).trans (by linarith)
  exact ⟨mul_nonneg (by positivity) (mul_nonneg (by positivity) (F.nonneg i _ hu)),
    mul_le_of_le_one_right (by positivity) hm⟩

variable [NeZero d] {C : Fin 3 → Type} [∀ i, Fintype (C i)]
variable (M : ∀ i, Frame (Fin d) (C i))

def outcomeRays (b : Config C) (i : Fin 3) := ray ((M i).row (b i))

theorem product_row (V : Encoder (triple d)) (b : Config C) :
    (compress V (productFrame M)).row b =
      fun j => (↑(∏ i, Real.sqrt (energy ((M i).row (b i)))) : ℂ) *
        projectRay V (outcomeRays M b) j := by
  funext j
  simp only [compress,productFrame,projectRay,productRay,outcomeRays,Complex.ofReal_prod,
    Finset.mul_sum,← mul_assoc,← Finset.prod_mul_distrib,recover]

theorem Tests.average_eq (F : Tests S) (V : Encoder (triple d)) (i : R) :
    F.average (transposeBloch (compress V (productFrame M))) i =
    (Distribution.independent fun j => (M j).sampling).mean
      (fun b => score V (F.f i) (outcomeRays M b)) := by
  apply Finset.sum_congr rfl
  intro b _
  change moment (F.f i) ((compress V (productFrame M)).row b) =
    (∏ j, energy ((M j).row (b j)) / d) * ((d : ℝ)^3 *
      moment (F.f i) (projectRay V (outcomeRays M b)))
  rw [product_row,moment_scale,Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin,← Finset.prod_pow]
  simp only [Real.sq_sqrt (energy_nonneg _)]
  rw [← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero 3 (by exact_mod_cast NeZero.ne d))]

end
end SingleCopyGisin.Svetlichny
