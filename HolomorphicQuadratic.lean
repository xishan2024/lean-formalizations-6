module

public import DoubleRootDet
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

namespace SingleCopyGisin.PairPencil

theorem half_cpow_sq (z : ℂ) : (z ^ (1 / 2 : ℂ)) ^ (2 : ℕ) = z := by
  rw [← Complex.cpow_mul_nat]
  norm_num

theorem locally_split_quadratic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (a b c : E → ℂ) (U : Set E) (ho : IsOpen U)
    (ha : DifferentiableOn ℂ a U) (hb : DifferentiableOn ℂ b U)
    (hc : DifferentiableOn ℂ c U)
    (x₀ : E) (hx₀ : x₀ ∈ U) (ha₀ : a x₀ ≠ 0)
    (hdisc : b x₀ ^ 2 - 4*a x₀*c x₀ ≠ 0) :
    ∃ V ⊆ U, IsOpen V ∧ IsPreconnected V ∧ x₀ ∈ V ∧
    ∃ r s : E → ℂ, DifferentiableOn ℂ r V ∧ DifferentiableOn ℂ s V ∧
      ∀ x ∈ V, r x ≠ s x ∧
        a x*(r x)^2 + b x*r x + c x = 0 ∧
        a x*(s x)^2 + b x*s x + c x = 0 := by
  let δ (x : E) := b x ^ 2 - 4*a x*c x
  have hδ : DifferentiableOn ℂ δ U := by
    simpa only [δ,pow_two] using! (hb.mul hb).sub (((differentiableOn_const (4:ℂ)).mul ha).mul hc)
  let q : ℂ := δ x₀
  have hq : q ≠ 0 := hdisc
  let w (x : E) := δ x / q
  have hw : DifferentiableOn ℂ w U := by simpa only [w, div_eq_mul_inv] using! hδ.mul (differentiableOn_const q⁻¹)
  have hw₀ : w x₀ ∈ Complex.slitPlane := by simp [w,q,hq,Complex.mem_slitPlane_iff]
  have hA : ∀ᶠ x in nhds x₀, a x ≠ 0 :=
    (ha.continuousOn.continuousAt (ho.mem_nhds hx₀)).eventually_mem (isOpen_ne.mem_nhds ha₀)
  have hW : ∀ᶠ x in nhds x₀, w x ∈ Complex.slitPlane :=
    (hw.continuousOn.continuousAt (ho.mem_nhds hx₀)).eventually_mem
      (Complex.isOpen_slitPlane.mem_nhds hw₀)
  have hU : ∀ᶠ x in nhds x₀, x ∈ U := ho.mem_nhds hx₀
  have hAll : {x | x ∈ U ∧ a x ≠ 0 ∧ w x ∈ Complex.slitPlane} ∈ nhds x₀ := hU.and (hA.and hW)
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp hAll
  let V := Metric.ball x₀ ε
  have hV : V ⊆ U := fun x hx => (hBall hx).1
  have hVa : ∀ x ∈ V, a x ≠ 0 := fun x hx => (hBall hx).2.1
  have hVw : ∀ x ∈ V, w x ∈ Complex.slitPlane := fun x hx => (hBall hx).2.2
  let d (x : E) := q ^ (1/2:ℂ) * w x ^ (1/2:ℂ)
  have hd : DifferentiableOn ℂ d V := (differentiableOn_const _).mul ((hw.mono hV).cpow_const hVw)
  let r (x : E) := (-b x + d x)/(2*a x)
  let s (x : E) := (-b x - d x)/(2*a x)
  have hd2 : ∀ x, d x ^ 2 = δ x := by
    intro x
    rw [show d x = q ^ (1/2:ℂ) * w x ^ (1/2:ℂ) by rfl, mul_pow,half_cpow_sq,half_cpow_sq]
    exact (mul_div_cancel₀ _ hq)
  have hden : ∀ x ∈ V, 2*a x ≠ 0 := fun x hx => mul_ne_zero (by norm_num) (hVa x hx)
  have hDen : DifferentiableOn ℂ (fun x => 2*a x) V := (differentiableOn_const _).mul (ha.mono hV)
  refine ⟨V,hV,Metric.isOpen_ball, (convex_ball x₀ ε).isPreconnected,
    Metric.mem_ball_self hε,r,s,?_,?_,?_⟩
  · simpa only [r,div_eq_mul_inv] using! (((hb.mono hV).neg).add hd).mul (hDen.inv hden)
  · simpa only [s,div_eq_mul_inv] using! (((hb.mono hV).neg).sub hd).mul (hDen.inv hden)
  intro x hx
  have hdne : d x ≠ 0 := by
    intro hh
    have hz : w x ≠ 0 := Complex.slitPlane_ne_zero (hVw x hx)
    apply hz
    have HH := hd2 x
    rw [hh,zero_pow (by norm_num : (2:ℕ) ≠ 0)] at HH
    simp [w,← HH]
  refine ⟨?_,?_,?_⟩
  · intro he
    have HH := (div_left_inj' (hden x hx)).mp he
    apply hdne
    linear_combination HH / 2
  · change a x*((-b x + d x)/(2*a x))^2 + b x*((-b x+d x)/(2*a x))+c x = 0
    have Hd : d x ^ 2 = b x ^ 2 - 4*a x*c x := hd2 x
    field_simp [hVa x hx]
    linear_combination Hd
  · change a x*((-b x - d x)/(2*a x))^2 + b x*((-b x-d x)/(2*a x))+c x = 0
    have Hd : d x ^ 2 = b x ^ 2 - 4*a x*c x := hd2 x
    field_simp [hVa x hx]
    linear_combination Hd

end SingleCopyGisin.PairPencil
#print axioms SingleCopyGisin.PairPencil.locally_split_quadratic
