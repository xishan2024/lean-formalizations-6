module
public import PrivateTimeOrderedModel
public import RankProductNS2

@[expose] public section
namespace SingleCopyGisin.TimeOrdered
open scoped BigOperators

variable {I : Type} [Fintype I] [DecidableEq I]
variable {X A : I → Type} [∀ i, Fintype (A i)]

/-- Group the old NS₂ summands by cut, using the same hidden responses
for every order. This is a T₂ representation as well as a K₂ one. -/
noncomputable def ns2_to_orderInvariantT2 {P : Config X → Config A → ℝ}
    (m : NS2 P) : OrderInvariantT2 P := by
  classical
  let J (c : Cut I) := {j : Fin m.count // m.cut j = c}
  let e (c : Cut I) : J c ≃ Fin (Fintype.card (J c)) := Fintype.equivFin _
  let q (c : Cut I) (j : J c) : Component X A c := j.property ▸ m.box j.val
  have hq (c : Cut I) (j : J c) (x : Config X) (a : Config A) :
      (q c j).prob x a = (m.box j.val).prob x a := by
    have H {c c' : Cut I} (h : c = c') (u : Component X A c) :
        ((h ▸ u : Component X A c')).prob x a = u.prob x a := by
      subst c'
      rfl
    exact H j.property (m.box j.val)
  let Q (c : Cut I) (x : Config X) (a : Config A) :=
    ∑ j : J c, m.weight j.val * (q c j).prob x a
  let M (c : Cut I) := ∑ j : J c, m.weight j.val
  let mTO (c : Cut I) : UniversalOrderedDecomposition c (Q c) := {
    count := Fintype.card (J c)
    weight := fun j => m.weight ((e c).symm j).val
    weight_nonneg := fun j => m.weight_nonneg ((e c).symm j).val
    left := fun j o => OrderedBox.ofBox o (q c ((e c).symm j)).left
    right := fun j t => OrderedBox.ofBox t (q c ((e c).symm j)).right
    left_prefix := fun _ _ _ _ _ _ _ _ _ => rfl
    right_prefix := fun _ _ _ _ _ _ _ _ _ => rfl
    represents := by
      intro o t x a
      unfold Q
      exact ((e c).symm.sum_comp
        (fun j : J c => m.weight j.val * (q c j).prob x a)).symm }
  have sumByCut (f : Fin m.count → ℝ) :
      (∑ c : Cut I, ∑ j : J c, f j.val) = ∑ j, f j := by
    calc
      _ = ∑ c : Cut I, ∑ j ∈ Finset.univ.filter (fun j => m.cut j = c), f j := by
        apply Finset.sum_congr rfl
        intro c _
        symm
        exact Finset.sum_subtype _ (fun j => by simp [J]) f
      _ = _ := Finset.sum_fiberwise Finset.univ m.cut f
  refine {
    contribution := Q
    mass := M
    mass_total := (sumByCut m.weight).trans m.weight_total
    ordered := mTO
    ordered_mass := fun c => (e c).symm.sum_comp (fun j : J c => m.weight j.val)
    represents := ?_ }
  intro x a
  rw [m.decomposes]
  exact (sumByCut (fun j => m.weight j * (m.box j).prob x a)).symm.trans
    (Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => by rw [hq c j])

/-- The finite single-copy projective witness for the larger model class. -/
def HasFiniteOrderInvariantK2Witness {n : ℕ} {d : Fin n → ℕ} (ψ : PureState d) : Prop :=
  ∃ (m : Fin n → ℕ) (_ : ∀ i, 0 < m i)
    (menu : (i : Fin n) → Fin (m i) → Basis (d i)),
    ¬ Nonempty (OrderInvariantK2
      (fun (x : (i : Fin n) → Fin (m i)) (a : Word d) => born ψ (fun i => menu i (x i)) a))

/-- The necessity direction uses the product-state NS₂ response, which
also gives a valid order-invariant K₂ response. -/
theorem genuine_of_finite_orderInvariantK2_witness {n : ℕ} {d : Fin n → ℕ}
    (ψ : PureState d) (h : HasFiniteOrderInvariantK2Witness ψ) : Genuine ψ := by
  intro S hS hSu hprod
  obtain ⟨m,hm,U,hU⟩ := h
  obtain ⟨q⟩ := product_across_ns2_for_every_menu ψ ⟨S,hS,hSu⟩ hprod U
  exact hU ⟨(ns2_to_orderInvariantT2 q).toK2⟩

#print axioms ns2_to_orderInvariantT2
#print axioms genuine_of_finite_orderInvariantK2_witness
end SingleCopyGisin.TimeOrdered
