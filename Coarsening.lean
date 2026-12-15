module

public import SingleCopyGisin

@[expose] public section

namespace SingleCopyGisin
section Coarsening
variable {I : Type} [Fintype I] [DecidableEq I]
variable {X A B : I → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]

def mapOutcome (q : ∀ i, A i → B i) (a : Config A) : Config B := fun i => q i (a i)

noncomputable def coarseProb (q : ∀ i, A i → B i)
    (p : Config X → Config A → ℝ) (x : Config X) (b : Config B) : ℝ := by
  classical
  exact ∑ a, if mapOutcome q a = b then p x a else 0

theorem sum_coarse_test (q : ∀ i, A i → B i)
    (p : Config X → Config A → ℝ) (x : Config X)
    (T : Config B → Prop) [DecidablePred T] :
    (∑ b, if T b then coarseProb q p x b else 0) =
      ∑ a, if T (mapOutcome q a) then p x a else 0 := by
  classical
  unfold coarseProb
  have h (b : Config B) :
      (if T b then ∑ a : Config A, if mapOutcome q a = b then p x a else 0 else 0) =
        ∑ a : Config A, if mapOutcome q a = b then (if T b then p x a else 0) else 0 := by
    by_cases hb : T b <;> simp [hb]
  simp_rw [h]
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq']

theorem coarse_noSignalling (q : ∀ i, A i → B i) {p : Config X → Config A → ℝ}
    (hp : NoSignalling p) : NoSignalling (coarseProb q p) := by
  classical
  intro S x y b hxy
  rw [sum_coarse_test, sum_coarse_test]
  have group (z : Config X) :
      (∑ a : Config A, if restrict S (mapOutcome q a) = b then p z a else 0) =
      ∑ u : (i : S) → A i, if (fun i : S => q i (u i)) = b then
        (∑ a : Config A, if restrict S a = u then p z a else 0) else 0 := by
    have hh (u : (i : S) → A i) :
        (if (fun i : S => q i (u i)) = b then
          (∑ a : Config A, if restrict S a = u then p z a else 0) else 0) =
        ∑ a : Config A, if restrict S a = u then
          (if (fun i : S => q i (u i)) = b then p z a else 0) else 0 := by
      split <;> simp_all
    simp_rw [hh]
    rw [Finset.sum_comm]
    simp [Finset.sum_ite_eq',restrict,mapOutcome] <;> rfl
  rw [group x, group y]
  exact Finset.sum_congr rfl fun u _ => by rw [hp S x y u hxy]

noncomputable def Box.coarse (P : Box X A) (q : ∀ i, A i → B i) : Box X B := by
  classical
  refine ⟨coarseProb q P.prob, ?_, ?_, coarse_noSignalling q P.noSignalling⟩
  · intro x b
    exact Finset.sum_nonneg fun a _ => by split; exact P.nonneg _ _; exact le_rfl
  · intro x
    simpa only [if_true] using
      (sum_coarse_test q P.prob x (fun _ => True)).trans (by simpa using P.total x)


def splitOutcome (S : Finset I) (D : I → Type) :
    Config D ≃ (((i : S) → D i) × ((i : (Sᶜ : Finset I)) → D i)) where
  toFun a := (restrict S a, restrict Sᶜ a)
  invFun a i := if h : i ∈ S then a.1 ⟨i,h⟩ else a.2 ⟨i,Finset.mem_compl.mpr h⟩
  left_inv a := by funext i; by_cases h : i ∈ S <;> simp [restrict,h]
  right_inv a := by
    apply Prod.ext
    · funext i; simp [restrict,i.property]
    · funext i
      have hh := Finset.mem_compl.mp i.property
      simp [restrict,hh]

theorem coarseComponent_prob {c : Cut I} (P : Component X A c)
    (q : ∀ i, A i → B i) (x : Config X) (b : Config B) :
    coarseProb q P.prob x b =
      (P.left.coarse (fun i => q i)).prob (restrict c.val x) (restrict c.val b) *
      (P.right.coarse (fun i => q i)).prob (restrict c.valᶜ x) (restrict c.valᶜ b) := by
  classical
  let S := c.val
  let e := splitOutcome S A
  let e' := splitOutcome S B
  have restrictL (u : ((i : S) → A i) × ((i : (Sᶜ : Finset I)) → A i)) :
      restrict S (e.symm u) = u.1 := congrArg Prod.fst (e.apply_symm_apply u)
  have restrictR (u : ((i : S) → A i) × ((i : (Sᶜ : Finset I)) → A i)) :
      restrict Sᶜ (e.symm u) = u.2 := congrArg Prod.snd (e.apply_symm_apply u)
  have test (u : ((i : S) → A i) × ((i : (Sᶜ : Finset I)) → A i)) :
      mapOutcome q (e.symm u) = b ↔
      mapOutcome (fun i : S => q i) u.1 = restrict S b ∧
      mapOutcome (fun i : (Sᶜ : Finset I) => q i) u.2 = restrict Sᶜ b := by
    have eqL : restrict S (mapOutcome q (e.symm u)) =
        mapOutcome (fun i : S => q i) u.1 := by
      exact congrArg (mapOutcome (fun i : S => q i)) (restrictL u)
    have eqR : restrict Sᶜ (mapOutcome q (e.symm u)) =
        mapOutcome (fun i : (Sᶜ : Finset I) => q i) u.2 := by
      exact congrArg (mapOutcome (fun i : (Sᶜ : Finset I) => q i)) (restrictR u)
    rw [← eqL, ← eqR, ← Prod.mk.injEq]
    exact e'.injective.eq_iff.symm
  change (∑ a : Config A, if mapOutcome q a = b then P.prob x a else 0) = _
  rw [← e.symm.sum_comp (fun a : Config A => if mapOutcome q a = b then P.prob x a else 0),
      Fintype.sum_prod_type]
  change _ = (∑ u : (i : S) → A i, if mapOutcome (fun i : S => q i) u = restrict S b then
    P.left.prob (restrict S x) u else 0) *
    (∑ v : (i : (Sᶜ : Finset I)) → A i, if mapOutcome (fun i : (Sᶜ : Finset I) => q i) v = restrict Sᶜ b then
    P.right.prob (restrict Sᶜ x) v else 0)
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  change (if mapOutcome q (e.symm (u,v)) = b then
    P.left.prob (restrict S x) (restrict S (e.symm (u,v))) *
      P.right.prob (restrict Sᶜ x) (restrict Sᶜ (e.symm (u,v))) else 0) = _
  simp only [test, restrictL, restrictR]
  by_cases hu : mapOutcome (fun i : S => q i) u = restrict S b <;>
    by_cases hv : mapOutcome (fun i : (Sᶜ : Finset I) => q i) v = restrict Sᶜ b <;>
    simp only [hu,hv,true_and,false_and,and_false,if_true,if_false,zero_mul,mul_zero]

noncomputable def NS2.coarse {p : Config X → Config A → ℝ}
    (h : NS2 p) (q : ∀ i, A i → B i) : NS2 (coarseProb q p) := by
  classical
  refine ⟨h.count,h.cut,h.weight,h.weight_nonneg,h.weight_total,
    fun k => ⟨(h.box k).left.coarse (fun i => q i), (h.box k).right.coarse (fun i => q i)⟩,?_⟩
  intro x b
  have term (k : Fin h.count) :
      (Component.prob (⟨(h.box k).left.coarse (fun i => q i),
        (h.box k).right.coarse (fun i => q i)⟩ : Component X B (h.cut k)) x b) =
        coarseProb q (h.box k).prob x b := (coarseComponent_prob (h.box k) q x b).symm
  simp_rw [term]
  unfold coarseProb
  simp_rw [h.decomposes]
  change (∑ a : Config A, if mapOutcome q a = b then
    ∑ k, h.weight k * (h.box k).prob x a else 0) =
    ∑ k, h.weight k * (∑ a : Config A, if mapOutcome q a = b then (h.box k).prob x a else 0)
  simp_rw [Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  split_ifs <;> simp_all

#print axioms NS2.coarse

theorem coarseProb_eq_of_padding {q : ∀ i, A i → B i}
    (embed : Config B → Config A) (hqe : ∀ b, mapOutcome q (embed b) = b)
    (p : Config X → Config A → ℝ)
    (h0 : ∀ x a, a ≠ embed (mapOutcome q a) → p x a = 0)
    (x : Config X) (b : Config B) :
    coarseProb q p x b = p x (embed b) := by
  classical
  unfold coarseProb
  rw [Finset.sum_eq_single (embed b)]
  · simp [hqe]
  · intro a _ ha
    by_cases he : mapOutcome q a = b
    · have hz := h0 x a (by simpa only [he] using ha)
      simp [he,hz]
    · simp [he]
  · simp

theorem not_ns2_of_zero_padding {q : ∀ i, A i → B i}
    (embed : Config B → Config A) (hqe : ∀ b, mapOutcome q (embed b) = b)
    (p : Config X → Config A → ℝ)
    (h0 : ∀ x a, a ≠ embed (mapOutcome q a) → p x a = 0)
    (h : ¬ Nonempty (NS2 (fun x b => p x (embed b)))) : ¬ Nonempty (NS2 p) := by
  rintro ⟨hP⟩
  apply h
  have he : coarseProb q p = fun x b => p x (embed b) :=
    funext fun x => funext fun b => coarseProb_eq_of_padding embed hqe p h0 x b
  exact ⟨he ▸ hP.coarse q⟩

#print axioms not_ns2_of_zero_padding

end Coarsening
end SingleCopyGisin
