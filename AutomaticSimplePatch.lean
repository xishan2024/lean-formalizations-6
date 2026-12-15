module

public import CompatiblePencil
public import SimpleRootIndependence

@[expose] public section

namespace SingleCopyGisin.PairPencil
open scoped BigOperators Matrix

/-- On a regular simple-root chart, verify the factor-ray hypotheses
of the fixed-frame lemma directly from the actual pencil coefficients. -/
theorem singular_simple_root_patch_actual
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (K : E → Fin 2 → Fin 2 → Fin 2 → ℂ)
    (r s : E → ℂ) (U : Set E) (ho : IsOpen U) (hc : IsPreconnected U)
    (hK : ∀ i a b, DifferentiableOn ℂ (fun x => K x i a b) U)
    (hr : DifferentiableOn ℂ r U) (hs : DifferentiableOn ℂ s U)
    (hsep : ∀ x ∈ U, r x ≠ s x)
    (hdet : ∀ x ∈ U, minor2 (fun a b => K x 0 a b + r x*K x 1 a b) = 0 ∧
      minor2 (fun a b => K x 0 a b + s x*K x 1 a b) = 0)
    (hpiv : ∀ x ∈ U, K x 0 0 0 + r x*K x 1 0 0 ≠ 0 ∧
      K x 0 0 0 + s x*K x 1 0 0 ≠ 0)
    (hent : ∀ x ∈ U, ∃ z, minor2 (fun a b => K x 0 a b + z*K x 1 a b) ≠ 0)
    (hsing : ∀ x ∈ U, ¬ Function.Injective (reducedB (K x)) ∧
      ¬ Function.Injective (reducedB (swapOutput (K x))))
    (x₀ : E) (hx₀ : x₀ ∈ U) :
    ∃ A B : Fin 2 → Fin 2 → ℂ,
      (gram A 0 1 = 0 ∧ gram B 0 1 = 0) ∧
      ∀ x ∈ U, ∃ c : Fin 2 → ℂ, c 0 ≠ 0 ∧ c 1 ≠ 0 ∧
        changePencil (K x) (pencilRootColumns (r x) (s x)) =
          productColumns (fun j i => c j * A j i) B := by
  let R (x : E) (a b : Fin 2) := K x 0 a b+r x*K x 1 a b
  let S (x : E) (a b : Fin 2) := K x 0 a b+s x*K x 1 a b
  let c (x : E) (i : Fin 2) := if i=0 then R x 0 0 else S x 0 0
  let f (x : E) := R x 1 0/R x 0 0
  let g (x : E) := S x 1 0/S x 0 0
  let b (x : E) := R x 0 1/R x 0 0
  let d (x : E) := S x 0 1/S x 0 0
  let A x j i := c x j * rayFamily (f x) (g x) j i
  let B x := rayFamily (b x) (d x)
  have hdR (a b : Fin 2) : DifferentiableOn ℂ (fun x => R x a b) U :=
    (hK 0 a b).add (hr.mul (hK 1 a b))
  have hdS (a b : Fin 2) : DifferentiableOn ℂ (fun x => S x a b) U :=
    (hK 0 a b).add (hs.mul (hK 1 a b))
  have hprod (x : E) (hx : x ∈ U) :
      changePencil (K x) (pencilRootColumns (r x) (s x)) = productColumns (A x) (B x) := by
    funext j a b'
    fin_cases j
    · have E₀ := (pencilRootColumns_eval (K x) (r x) (s x) a b').1
      have E₁ := pivot_product_root (R x) (hdet x hx).1 (hpiv x hx).1 a b'
      change changePencil (K x) (pencilRootColumns (r x) (s x)) 0 a b' =
        productColumns (A x) (B x) 0 a b'
      rw [E₀]
      change R x a b' = _
      simpa [A,B,productColumns,rayFamily,affineRay,c,f,b] using E₁
    · have E₀ := (pencilRootColumns_eval (K x) (r x) (s x) a b').2
      have E₁ := pivot_product_root (S x) (hdet x hx).2 (hpiv x hx).2 a b'
      change changePencil (K x) (pencilRootColumns (r x) (s x)) 1 a b' =
        productColumns (A x) (B x) 1 a b'
      rw [E₀]
      change S x a b' = _
      simpa [A,B,productColumns,rayFamily,affineRay,c,g,d] using E₁
  have hin (x : E) (hx : x ∈ U) : minor2 (factorColumns (A x)) ≠ 0 ∧ minor2 (factorColumns (B x)) ≠ 0 := by
    obtain ⟨z,hz⟩ := hent x hx
    exact root_factors_independent_from_entangled (K x) (r x) (s x) z (hsep x hx)
      (A x) (B x) (hprod x hx) hz
  have hn (x : E) (hx : x ∈ U) (j : Fin 2) : c x j ≠ 0 := by
    fin_cases j
    · simpa [c] using (hpiv x hx).1
    · simpa [c] using (hpiv x hx).2
  have ag (j : Fin 2) (x : E) (hx : x ∈ U) : gram (A x) j j ≠ 0 :=
    determinant_nonzero_gram_diagonal _ (hin x hx).1 j
  have bg (j : Fin 2) (x : E) (hx : x ∈ U) : gram (B x) j j ≠ 0 :=
    determinant_nonzero_gram_diagonal _ (hin x hx).2 j
  have hf : DifferentiableOn ℂ f U := by
    simpa only [f,div_eq_mul_inv] using! (hdR 1 0).mul ((hdR 0 0).inv (fun x hx => (hpiv x hx).1))
  have hg : DifferentiableOn ℂ g U := by
    simpa only [g,div_eq_mul_inv] using! (hdS 1 0).mul ((hdS 0 0).inv (fun x hx => (hpiv x hx).2))
  have hb : DifferentiableOn ℂ b U := by
    simpa only [b,div_eq_mul_inv] using! (hdR 0 1).mul ((hdR 0 0).inv (fun x hx => (hpiv x hx).1))
  have hd : DifferentiableOn ℂ d U := by
    simpa only [d,div_eq_mul_inv] using! (hdS 0 1).mul ((hdS 0 0).inv (fun x hx => (hpiv x hx).2))
  have hconst := singular_patch_fixed_factor_frames U ho hc K r s f g b d c hf hg hb hd
    hprod hsep (fun x hx => (hin x hx).1) (fun x hx => (hin x hx).2) hn
    (fun x hx j => ag j x hx) (fun x hx j => bg j x hx) hsing hx₀
  have H := (both_original_reductions_singular_iff _ _ _ (hsep x₀ hx₀) _ _
      (hprod x₀ hx₀) (hin x₀ hx₀).1 (hin x₀ hx₀).2
      (ag 0 x₀ hx₀) (ag 1 x₀ hx₀) (bg 0 x₀ hx₀) (bg 1 x₀ hx₀)).mp (hsing x₀ hx₀)
  refine ⟨rayFamily (f x₀) (g x₀),B x₀,⟨?_,H.2⟩,fun x hx => ⟨c x,hn x hx 0,hn x hx 1,hconst x hx⟩⟩
  have Hscale : gram (A x₀) 0 1 = c x₀ 0 * star (c x₀ 1) * gram (rayFamily (f x₀) (g x₀)) 0 1 := by
    simp only [A,gram,Fin.sum_univ_two,star_mul]
    ring
  rw [Hscale] at H
  exact (mul_eq_zero.mp H.1).resolve_left (mul_ne_zero (hn x₀ hx₀ 0) (star_ne_zero.mpr (hn x₀ hx₀ 1)))

end SingleCopyGisin.PairPencil
#print axioms SingleCopyGisin.PairPencil.singular_simple_root_patch_actual
