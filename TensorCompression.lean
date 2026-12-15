module

public import Coarsening

@[expose] public section

namespace SingleCopyGisin
open scoped BigOperators

section BornLift
variable {n : ℕ} {d k : Fin n → ℕ}

noncomputable def liftTensor (V : (i : Fin n) → Fin (d i) → Fin (k i) → ℂ)
    (f : Word k → ℂ) (z : Word d) : ℂ :=
  ∑ a : Word k, (∏ i : Fin n, V i (z i) (a i)) * f a

theorem measuredAmplitude_lift (V : (i : Fin n) → Fin (d i) → Fin (k i) → ℂ)
    (f : Word k → ℂ) (U : (i : Fin n) → Basis (d i)) (b : Word d) :
    (∑ z : Word d, (∏ i, star ((U i).coef (z i) (b i))) * liftTensor V f z) =
    ∑ a : Word k, (∏ i : Fin n, ∑ z : Fin (d i), star ((U i).coef z (b i)) * V i z (a i)) * f a := by
  classical
  simp only [liftTensor, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp_rw [← mul_assoc, ← Finset.prod_mul_distrib]
  rw [← Finset.sum_mul]
  congr 1
  symm
  exact Fintype.prod_sum _

theorem born_lift_eq_on_support {ψ : PureState d} {φ : PureState k}
    (V : (i : Fin n) → Fin (d i) → Fin (k i) → ℂ)
    (hψ : ψ.amp = liftTensor V φ.amp)
    (U : (i : Fin n) → Basis (d i)) (W : (i : Fin n) → Basis (k i))
    (e : ∀ i, Fin (k i) → Fin (d i))
    (cross : ∀ i b a,
      (∑ z : Fin (d i), star ((U i).coef z (e i b)) * V i z a) =
      star ((W i).coef a b))
    (b : Word k) :
    born ψ U (fun i => e i (b i)) = born φ W b := by
  unfold born
  rw [hψ, measuredAmplitude_lift]
  simp_rw [cross]

theorem born_lift_eq_zero_off_support {ψ : PureState d} {φ : PureState k}
    (V : (i : Fin n) → Fin (d i) → Fin (k i) → ℂ)
    (hψ : ψ.amp = liftTensor V φ.amp)
    (U : (i : Fin n) → Basis (d i)) (b : Word d) (j : Fin n)
    (cross0 : ∀ a, (∑ z : Fin (d j), star ((U j).coef z (b j)) * V j z a) = 0) :
    born ψ U b = 0 := by
  classical
  unfold born
  rw [hψ, measuredAmplitude_lift]
  have H (a : Word k) :
      (∏ i : Fin n, ∑ z : Fin (d i), star ((U i).coef z (b i)) * V i z (a i)) = 0 := by
    exact Finset.prod_eq_zero (Finset.mem_univ j) (cross0 (a j))
  simp only [H, zero_mul, Finset.sum_const_zero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]

#print axioms born_lift_eq_on_support
#print axioms born_lift_eq_zero_off_support

theorem hasFiniteNS2Witness_of_lifted_menus {ψ : PureState d} {φ : PureState k}
    (V : (i : Fin n) → Fin (d i) → Fin (k i) → ℂ)
    (hψ : ψ.amp = liftTensor V φ.amp)
    (e : ∀ i, Fin (k i) → Fin (d i)) (r : ∀ i, Fin (d i) → Fin (k i))
    (hre : ∀ i b, r i (e i b) = b)
    (lift : ∀ i, Basis (k i) → Basis (d i))
    (cross : ∀ i W b a,
      (∑ z : Fin (d i), star ((lift i W).coef z (e i b)) * V i z a) =
        star (W.coef a b))
    (off : ∀ i W b, (∀ c, e i c ≠ b) → ∀ a,
      (∑ z : Fin (d i), star ((lift i W).coef z b) * V i z a) = 0)
    (h : HasFiniteNS2Witness φ) : HasFiniteNS2Witness ψ := by
  classical
  obtain ⟨m,hm,W,hW⟩ := h
  let E : Word k → Word d := fun a i => e i (a i)
  let P : Config (fun i : Fin n => Fin (m i)) → Word d → ℝ :=
    fun x b => born ψ (fun i => lift i (W i (x i))) b
  refine ⟨m,hm,fun i x => lift i (W i x),?_⟩
  change ¬ Nonempty (NS2 P)
  refine not_ns2_of_zero_padding (q := r) E ?_ P ?_ ?_
  · intro a
    funext i
    exact hre i (a i)
  · intro x b hb
    have hh : ∃ j, b j ≠ e j (r j (b j)) := by
      by_contra! H
      exact hb (funext H)
    obtain ⟨j,hj⟩ := hh
    have joff : ∀ c, e j c ≠ b j := by
      intro c E
      apply hj
      rw [← E,hre]
    exact born_lift_eq_zero_off_support V hψ _ b j (off j _ _ joff)
  · have he : (fun x b => P x (E b)) =
        (fun (x : Config (fun i : Fin n => Fin (m i))) (b : Word k) =>
          born φ (fun i => W i (x i)) b) := by
      funext x b
      exact born_lift_eq_on_support V hψ _ _ e (fun i => cross i _) b
    rw [he]
    exact hW

#print axioms hasFiniteNS2Witness_of_lifted_menus


theorem liftTensor_productAcross (ψ : PureState d) (φ : PureState k)
    (V : (i : Fin n) → Fin (d i) → Fin (k i) → ℂ)
    (hψ : ψ.amp = liftTensor V φ.amp) (S : Finset (Fin n))
    (h : ProductAcross φ S) : ProductAcross ψ S := by
  classical
  obtain ⟨f,g,hfg⟩ := h
  let L (z : (i : S) → Fin (d i)) (a : (i : S) → Fin (k i)) : ℂ :=
    ∏ i : S, V i (z i) (a i)
  let R (z : (i : (Sᶜ : Finset (Fin n))) → Fin (d i))
      (a : (i : (Sᶜ : Finset (Fin n))) → Fin (k i)) : ℂ :=
    ∏ i : (Sᶜ : Finset (Fin n)), V i (z i) (a i)
  refine ⟨fun z => ∑ a, L z a * f a, fun z => ∑ a, R z a * g a, ?_⟩
  intro z
  rw [hψ]
  have splitProd (a : Word k) :
      (∏ i : Fin n, V i (z i) (a i)) = L (restrict S z) (restrict S a) *
        R (restrict Sᶜ z) (restrict Sᶜ a) := by
    change (∏ i : Fin n, V i (z i) (a i)) =
      (∏ i : S, V i (z i) (a i)) * (∏ i : (Sᶜ : Finset (Fin n)), V i (z i) (a i))
    let t : Fin n → ℂ := fun i => V i (z i) (a i)
    change (∏ i, t i) = (∏ i : S, t i) * (∏ i : (Sᶜ : Finset (Fin n)), t i)
    exact (Finset.prod_mul_prod_compl S t).symm.trans
      (congrArg₂ (· * ·) (Finset.prod_coe_sort S t).symm (Finset.prod_coe_sort Sᶜ t).symm)
  have splitAmp (a : Word k) : φ.amp a = f (restrict S a) * g (restrict Sᶜ a) := hfg a
  simp_rw [liftTensor, splitProd, splitAmp]
  let equiv := splitOutcome S (fun i => Fin (k i))
  rw [← equiv.symm.sum_comp
      (fun a : Word k => (L (restrict S z) (restrict S a) *
        R (restrict Sᶜ z) (restrict Sᶜ a)) *
        (f (restrict S a) * g (restrict Sᶜ a))), Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  have eqL : restrict S (equiv.symm (a,b)) = a :=
    congrArg Prod.fst (equiv.apply_symm_apply (a,b))
  have eqR : restrict Sᶜ (equiv.symm (a,b)) = b :=
    congrArg Prod.snd (equiv.apply_symm_apply (a,b))
  change (L (restrict S z) (restrict S (equiv.symm (a,b))) *
    R (restrict Sᶜ z) (restrict Sᶜ (equiv.symm (a,b)))) *
    (f (restrict S (equiv.symm (a,b))) * g (restrict Sᶜ (equiv.symm (a,b)))) = _
  rw [eqL,eqR]
  change L (restrict S z) a * R (restrict Sᶜ z) b * (f a * g b) =
    (L (restrict S z) a * f a) * (R (restrict Sᶜ z) b * g b)
  ring

theorem genuine_of_compression (ψ : PureState d) (φ : PureState k)
    (V : (i : Fin n) → Fin (d i) → Fin (k i) → ℂ)
    (hψ : ψ.amp = liftTensor V φ.amp) (h : Genuine ψ) : Genuine φ := by
  intro S h₁ h₂ hprod
  exact h S h₁ h₂ (liftTensor_productAcross ψ φ V hψ S hprod)

#print axioms genuine_of_compression

theorem liftTensor_comp {l : Fin n → ℕ}
    (V : (i : Fin n) → Fin (d i) → Fin (k i) → ℂ)
    (W : (i : Fin n) → Fin (k i) → Fin (l i) → ℂ)
    (f : Word l → ℂ) (z : Word d) :
    liftTensor V (liftTensor W f) z =
      liftTensor (fun i x y => ∑ a : Fin (k i), V i x a * W i a y) f z := by
  classical
  simp only [liftTensor, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp_rw [← mul_assoc, ← Finset.prod_mul_distrib]
  rw [← Finset.sum_mul]
  congr 1
  symm
  exact Fintype.prod_sum _

theorem liftTensor_id (f : Word d → ℂ) (z : Word d) :
    liftTensor (fun _ i j => if i = j then 1 else 0) f z = f z := by
  classical
  unfold liftTensor
  rw [Finset.sum_eq_single z]
  · simp
  · intro a _ ha
    have hx : ∃ i, z i ≠ a i := by
      by_contra! h
      exact ha (funext h).symm
    obtain ⟨i,hi⟩ := hx
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi), zero_mul]
  · simp

theorem liftTensor_adjoint_left_inverse
    (V : (i : Fin n) → Fin (d i) → Fin (k i) → ℂ)
    (hV : ∀ i a b,
      (∑ z : Fin (d i), star (V i z a) * V i z b) = if a = b then 1 else 0)
    (f : Word k → ℂ) :
    liftTensor (fun i a z => star (V i z a)) (liftTensor V f) = f := by
  funext z
  rw [liftTensor_comp]
  simp_rw [hV]
  exact liftTensor_id f z

#print axioms liftTensor_adjoint_left_inverse

end BornLift
end SingleCopyGisin
