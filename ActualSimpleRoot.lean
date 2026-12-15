module

public import UnrotateFrames

@[expose] public section

namespace SingleCopyGisin.PairPencil
open Matrix Filter
open scoped BigOperators Matrix

theorem simultaneous_singular_patch_fixed_roots
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (K : E → Fin 2 → Fin 2 → Fin 2 → ℂ) (U : Set E) (ho : IsOpen U)
    (hK : ∀ i a b, DifferentiableOn ℂ (fun x => K x i a b) U)
    (hsing : ∀ x ∈ U, ¬ Function.Injective (reducedB (K x)) ∧
      ¬ Function.Injective (reducedB (swapOutput (K x))))
    (x₀ : E) (hx : x₀ ∈ U) (ha₀ : minor2 (K x₀ 1) ≠ 0)
    (hdisc : (quadraticMiddle (K x₀ 0) (K x₀ 1))^2 -
      4*minor2 (K x₀ 1)*minor2 (K x₀ 0) ≠ 0)
    (hn : ∀ t : ℂ, (fun i j => K x₀ 0 i j + t*K x₀ 1 i j) ≠ 0) :
    ∃ V ⊆ U, IsOpen V ∧ x₀ ∈ V ∧
      ∃ A B : Fin 2 → Fin 2 → ℂ, (∀ j, gram A j j ≠ 0) ∧ (∀ j, gram B j j ≠ 0) ∧
      gram A 0 1 = 0 ∧ gram B 0 1 = 0 ∧
      ∀ x ∈ V, ∃ r s : ℂ, r ≠ s ∧ ∃ wt : Fin 2 → ℂ,
        changePencil (K x) (pencilRootColumns r s) = productColumns (fun j a => wt j * A j a) B := by
  let a x := minor2 (K x 1)
  let b x := quadraticMiddle (K x 0) (K x 1)
  let c x := minor2 (K x 0)
  have ha : DifferentiableOn ℂ a U := by
    dsimp [a,minor2]
    exact ((hK _ _ _).mul (hK _ _ _)).sub ((hK _ _ _).mul (hK _ _ _))
  have hb : DifferentiableOn ℂ b U := by
    dsimp [b,quadraticMiddle]
    exact ((((hK _ _ _).mul (hK _ _ _)).add ((hK _ _ _).mul (hK _ _ _))).sub
      ((hK _ _ _).mul (hK _ _ _))).sub ((hK _ _ _).mul (hK _ _ _))
  have hc : DifferentiableOn ℂ c U := by
    dsimp [c,minor2]
    exact ((hK _ _ _).mul (hK _ _ _)).sub ((hK _ _ _).mul (hK _ _ _))
  obtain ⟨W,hW,hWo,_,hWx,r,s,hr,hs,he⟩ := locally_split_quadratic a b c U ho ha hb hc x₀ hx ha₀ hdisc
  let R x : Mat2 := fun i j => K x 0 i j + r x*K x 1 i j
  let S x : Mat2 := fun i j => K x 0 i j + s x*K x 1 i j
  have hR x (hx' : x ∈ W) : minor2 (R x) = 0 := by
    rw [show R x = _ by rfl,pencil_minor_quad (K x 0) (K x 1) (r x)]
    exact (he x hx').2.1
  have hS x (hx' : x ∈ W) : minor2 (S x) = 0 := by
    rw [show S x = _ by rfl,pencil_minor_quad (K x 0) (K x 1) (s x)]
    exact (he x hx').2.2
  obtain ⟨M,N,hM,hN,hPr,hPs⟩ := common_unitary_pivot (R x₀) (S x₀) (hR x₀ hWx)
    (hS x₀ hWx) (hn (r x₀)) (hn (s x₀))
  let L x := rotateFirst (rotateSecond (K x) N) M
  have hL (i a b : Fin 2) : DifferentiableOn ℂ (fun x => L x i a b) W := by
    simp only [L,rotateFirst,rotateSecond,Fin.sum_univ_two]
    exact (((differentiableOn_const _).mul (((differentiableOn_const _).mul ((hK _ _ _).mono hW)).add
      ((differentiableOn_const _).mul ((hK _ _ _).mono hW)))).add
      ((differentiableOn_const _).mul (((differentiableOn_const _).mul ((hK _ _ _).mono hW)).add
      ((differentiableOn_const _).mul ((hK _ _ _).mono hW)))))
  have hRspin (x : E) (t : ℂ) :
      (fun i j => L x 0 i j + t*L x 1 i j) =
      rotateFirst (rotateSecond (fun _ i j => K x 0 i j+t*K x 1 i j) N) M 0 := by
    funext i j
    simp only [L,rotateFirst,rotateSecond,Fin.sum_univ_two]
    ring
  have hR₀ : L x₀ 0 0 0 + r x₀*L x₀ 1 0 0 ≠ 0 := by
    have H := congrFun (congrFun (hRspin x₀ (r x₀)) 0) 0
    rw [H]
    convert hPr using 1
    simp only [R,rotateFirst,rotateSecond,Fin.sum_univ_two]
    ring
  have hS₀ : L x₀ 0 0 0 + s x₀*L x₀ 1 0 0 ≠ 0 := by
    have H := congrFun (congrFun (hRspin x₀ (s x₀)) 0) 0
    rw [H]
    convert hPs using 1
    simp only [S,rotateFirst,rotateSecond,Fin.sum_univ_two]
    ring
  have hω := hWo.mem_nhds hWx
  have pr (f : E → ℂ) (hf : DifferentiableOn ℂ f W)
      (hnz : L x₀ 0 0 0 + f x₀*L x₀ 1 0 0 ≠ 0) :
      ∀ᶠ x in nhds x₀, L x 0 0 0 + f x*L x 1 0 0 ≠ 0 :=
    (((hL 0 0 0).add (hf.mul (hL 1 0 0))).continuousOn.continuousAt hω).eventually_mem
      (isOpen_ne.mem_nhds hnz)
  have ha' : ∀ᶠ x in nhds x₀, a x ≠ 0 :=
    (ha.continuousOn.continuousAt (ho.mem_nhds hx)).eventually_mem (isOpen_ne.mem_nhds ha₀)
  have hMem : {x | x ∈ W ∧ a x ≠ 0 ∧ (L x 0 0 0 + r x*L x 1 0 0 ≠ 0) ∧
    (L x 0 0 0 + s x*L x 1 0 0 ≠ 0)} ∈ nhds x₀ := by
    have T : ∀ᶠ x in nhds x₀, x ∈ W := hω
    exact T.and (ha'.and ((pr r hr hR₀).and (pr s hs hS₀)))
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp hMem
  let V := Metric.ball x₀ ε
  have hVW : V ⊆ W := fun _ h => (hBall h).1
  have hxV : x₀ ∈ V := Metric.mem_ball_self hε
  have hnon (x) (h : x ∈ V) : minor2 (L x 1) ≠ 0 := by
    rw [show L x = _ by rfl,minor_rotate]
    exact mul_ne_zero (mul_ne_zero (minor_unitary_ne _ hM) (minor_unitary_ne _ hN)) (hBall h).2.1
  have heL (x) (h : x∈V) :
      ∃ z : ℂ, minor2 (fun i j => L x 0 i j + z*L x 1 i j) ≠ 0 := by
    have haa := hnon x h
    by_contra! HH
    have H0 := HH 0
    have H1 := HH 1
    have H2 := HH (-1)
    rw [pencil_minor_quad (L x 0) (L x 1)] at H0 H1 H2
    apply haa
    linear_combination (H1+H2)/2-H0
  have bothSing (x : E) (h : x ∈ V) : ¬ Function.Injective (reducedB (L x)) ∧
    ¬ Function.Injective (reducedB (swapOutput (L x))) := by
    simp only [L,swap_rotateFirst,swap_rotateSecond,←hermitianInjective_reduce_iff,
      hermitianInjective_rotateFirst _ M hM,hermitianInjective_rotateFirst _ N hN,
      hermitianInjective_rotateSecond _ M hM,hermitianInjective_rotateSecond _ N hN]
    simpa only [←hermitianInjective_reduce_iff] using hsing x (hW (hVW h))
  have hdetBoth (x : E) (h : x ∈ V) :
      minor2 (fun i j => L x 0 i j+r x*L x 1 i j)=0 ∧
      minor2 (fun i j => L x 0 i j+s x*L x 1 i j)=0 := by
    constructor
    · rw [hRspin,minor_rotate]
      change _ * _ * minor2 (R x)=0
      rw [hR x (hVW h),mul_zero]
    · rw [hRspin,minor_rotate]
      change _ * _ * minor2 (S x)=0
      rw [hS x (hVW h),mul_zero]
  obtain ⟨A,B,⟨hA,hB⟩,hAB⟩ := singular_simple_root_patch_actual L r s V Metric.isOpen_ball
    (convex_ball _ _).isPreconnected (fun i a b => (hL i a b).mono hVW) (hr.mono hVW) (hs.mono hVW)
    (fun x h => (he x (hVW h)).1) hdetBoth
    (fun _ h => (hBall h).2.2) heL bothSing x₀ hxV
  obtain ⟨w,h0,h1,hw⟩ := hAB x₀ hxV
  obtain ⟨z,hz⟩ := heL x₀ hxV
  obtain ⟨MA,MB⟩ := root_factors_independent_from_entangled (L x₀) (r x₀) (s x₀) z
    (he x₀ hWx).1 _ _ hw hz
  have HAd j : gram A j j ≠ 0 := by
    have H := determinant_nonzero_gram_diagonal (fun i a => w i * A i a) MA j
    have E : gram (fun i a => w i*A i a) j j = w j*star (w j)*gram A j j := by
      simp only [gram,Fin.sum_univ_two,StarMul.star_mul]
      ring
    rw [E] at H
    exact right_ne_zero_of_mul H
  have HBd j := determinant_nonzero_gram_diagonal B MB j
  refine ⟨V,fun _ h => hW (hVW h),Metric.isOpen_ball,hxV, unrotateFactor M A,unrotateFactor N B,
    ?_,?_,?_,?_,?_⟩
  · intro j; simpa only [unrotateFactor_preserves_gram _ hM] using HAd j
  · intro j; simpa only [unrotateFactor_preserves_gram _ hN] using HBd j
  · simpa only [unrotateFactor_preserves_gram _ hM] using hA
  · simpa only [unrotateFactor_preserves_gram _ hN] using hB
  · intro x h
    obtain ⟨wt,_,_,hwt⟩ := hAB x h
    refine ⟨r x,s x,(he x (hVW h)).1,wt,?_⟩
    apply unrotate_real_product _ M N hM hN
    rw [← rotate_input_commute]
    exact hwt

end SingleCopyGisin.PairPencil
#print axioms SingleCopyGisin.PairPencil.simultaneous_singular_patch_fixed_roots
