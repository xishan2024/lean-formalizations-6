module

public import SourceCoordinatesWake
public import HolomorphicPair
public import PencilGlobal

@[expose] public section

open scoped BigOperators Matrix
namespace SingleCopyGisin.PairPencil

def affineRay (z : ℂ) (i : Fin 2) : ℂ := if i = 0 then 1 else z
def rayFamily (f g : ℂ) (j : Fin 2) : Fin 2 → ℂ :=
  affineRay (if j = 0 then f else g)

theorem affine_gram (f g : ℂ) :
    gram (rayFamily f g) 0 1 = 1 + f * star g := by
  simp [gram,rayFamily,affineRay,Fin.sum_univ_two]

/-- On the simple-root patch, simultaneous singularity makes both factor
frames independent of the outside bras. Ray scalars are not assumed constant. -/
theorem singular_patch_fixed_factor_frames
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (U : Set E) (hU : IsOpen U) (hC : IsPreconnected U)
    (K : E → Fin 2 → Fin 2 → Fin 2 → ℂ) (r s f g h j : E → ℂ)
    (c : E → Fin 2 → ℂ)
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    (hh : DifferentiableOn ℂ h U) (hj : DifferentiableOn ℂ j U)
    (hprod : ∀ x ∈ U, changePencil (K x) (pencilRootColumns (r x) (s x)) =
       productColumns
         (fun i a => c x i * rayFamily (f x) (g x) i a)
         (rayFamily (h x) (j x)))
    (hrs : ∀ x ∈ U, r x ≠ s x)
    (hfc : ∀ x ∈ U,
       minor2 (factorColumns (fun i a => c x i * rayFamily (f x) (g x) i a)) ≠ 0)
    (hhc : ∀ x ∈ U, minor2 (factorColumns (rayFamily (h x) (j x))) ≠ 0)
    (hnz : ∀ x ∈ U, ∀ i, c x i ≠ 0)
    (ha : ∀ x ∈ U, ∀ i, gram (fun k a => c x k * rayFamily (f x) (g x) k a) i i ≠ 0)
    (hb : ∀ x ∈ U, ∀ i, gram (rayFamily (h x) (j x)) i i ≠ 0)
    (hsing : ∀ x ∈ U, ¬ Function.Injective (reducedB (K x)) ∧
       ¬ Function.Injective (reducedB (swapOutput (K x))))
    {x₀ : E} (hx₀ : x₀ ∈ U) :
    ∀ x ∈ U, changePencil (K x) (pencilRootColumns (r x) (s x)) =
       productColumns
         (fun i a => c x i * rayFamily (f x₀) (g x₀) i a)
         (rayFamily (h x₀) (j x₀)) := by
  have hout : ∀ x ∈ U, (1 + star (f x) * g x = 0) ∧
      (1 + star (h x) * j x = 0) := by
    intro x hx
    obtain ⟨hl,hr⟩ := (both_original_reductions_singular_iff _ _ _
      (hrs x hx) _ _ (hprod x hx) (hfc x hx) (hhc x hx)
      (ha x hx 0) (ha x hx 1) (hb x hx 0) (hb x hx 1)).mp (hsing x hx)
    have hr' : 1 + h x * star (j x) = 0 := by rwa [affine_gram] at hr
    refine ⟨?_,?_⟩
    swap
    · simpa [star_add,star_mul,mul_comm] using congrArg star hr' 
    have he : gram (fun i a => c x i * rayFamily (f x) (g x) i a) 0 1 =
        (c x 0 * star (c x 1)) * (1 + f x * star (g x)) := by
      simp [gram, rayFamily, affineRay,Fin.sum_univ_two,star_mul]
      ring
    rw [he] at hl
    have hz := (mul_eq_zero.mp hl).resolve_left
      (mul_ne_zero (hnz x hx 0) (star_ne_zero.mpr (hnz x hx 1)))
    simpa [star_add,star_mul,mul_comm] using congrArg star hz
  intro x hx
  obtain ⟨ef,eg⟩ := holomorphic_orthogonal_coordinates_constant f g U hU hC hf hg
    (fun y hy => (hout y hy).1) hx hx₀
  obtain ⟨eh,ej⟩ := holomorphic_orthogonal_coordinates_constant h j U hU hC hh hj
    (fun y hy => (hout y hy).2) hx hx₀
  simpa only [ef,eg,eh,ej] using hprod x hx

#print axioms singular_patch_fixed_factor_frames

noncomputable def pairCoord (v w : Fin 2 → ℂ) : (Fin 2 → Fin 2 → ℂ) →ₗ[ℂ] ℂ where
  toFun K := ∑ a, ∑ b, v a * w b * K a b
  map_add' := by
    intro A B
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro c K
    simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum,RingHom.id_apply]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring

theorem pairCoord_product (v w A B : Fin 2 → ℂ) :
    pairCoord v w (fun a b => A a * B b) =
      (∑ a, v a*A a) * (∑ b, w b*B b) := by
  simp only [pairCoord,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- The two constant product rays on the patch give a global
fixed-coordinate disagreement zero, for each index of the new party. -/
theorem zero_pair_coordinate_of_patch
    {I : Type*} [Fintype I] [DecidableEq I]
    {D : I → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    (ψ : Fin 2 → Fin 2 → Fin 2 → ((i : I) → D i) → ℂ)
    (U : Set ((i : I) → D i → ℂ)) (hU : IsOpen U) (hN : U.Nonempty)
    (A B : Fin 2 → Fin 2 → ℂ) (v w : Fin 2 → ℂ)
    (hvanish : ∀ j, (∑ a, v a * A j a) * (∑ b, w b * B j b) = 0)
    (projected : ∀ x ∈ U, ∃ r s : ℂ, r ≠ s ∧ ∃ wt : Fin 2 → ℂ,
      changePencil (fun i a b => ∑ z, ψ i a b z * ∏ k, x k (z k))
        (pencilRootColumns r s) = productColumns (fun j a => wt j * A j a) B) :
    ∀ i z, pairCoord v w (fun a b => ψ i a b z) = 0 := by
  intro i z
  apply disagreement_absent_globally (fun z => pairCoord v w (fun a b => ψ i a b z)) U hU hN
  intro x hx
  let K (i a b : Fin 2) : ℂ := ∑ z, ψ i a b z * ∏ k, x k (z k)
  obtain ⟨r,s,hrs,wt,he⟩ := projected x hx
  change changePencil K (pencilRootColumns r s) = _ at he
  have hzero (j : Fin 2) : pairCoord v w (changePencil K (pencilRootColumns r s) j) = 0 := by
    rw [he]
    change pairCoord v w (fun a b => (wt j * A j a) * B j b) = 0
    rw [pairCoord_product]
    have H : (∑ a, v a * (wt j * A j a)) = wt j * ∑ a, v a * A j a := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      ring
    rw [H,mul_assoc,hvanish,mul_zero]
  have root0 : changePencil K (pencilRootColumns r s) 0 = K 0 + r • K 1 := by
    funext a b
    simpa using (pencilRootColumns_eval K r s a b).1
  have root1 : changePencil K (pencilRootColumns r s) 1 = K 0 + s • K 1 := by
    funext a b
    simpa using (pencilRootColumns_eval K r s a b).2
  have h1 := hzero 0
  have h2 := hzero 1
  rw [root0] at h1
  rw [root1] at h2
  obtain ⟨h0,h1⟩ := affine_from_two_roots hrs _ h1 h2
  have hi : pairCoord v w (K i) = 0 := by fin_cases i <;> assumption
  rw [← hi]
  change (∑ z, (∑ a, ∑ b, v a * w b * ψ i a b z) * ∏ k, x k (z k)) =
      ∑ a, ∑ b, v a * w b * (∑ z, ψ i a b z * ∏ k, x k (z k))
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro z _
  ring

#print axioms zero_pair_coordinate_of_patch
end SingleCopyGisin.PairPencil
