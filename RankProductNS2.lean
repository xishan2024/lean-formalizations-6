module

public import RankProductBorn

@[expose] public section

namespace SingleCopyGisin
open scoped BigOperators

variable {I : Type} [Fintype I] [DecidableEq I]
variable {d : I → ℕ} {X : I → Type}

theorem familyEnergy_nonneg (ψ : FamilyWord d → ℂ) : 0 ≤ familyEnergy ψ :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- A normalized product-basis Born group is a valid nonsignalling box,
even if the vector is entangled within this group. -/
noncomputable def familyBornBox (ψ : FamilyWord d → ℂ)
    (U : ∀ j, X j → Basis (d j)) (h : 0 < familyEnergy ψ) :
    Box X (fun j => Fin (d j)) where
  prob x a := familyBorn ψ (fun j => U j (x j)) a / familyEnergy ψ
  nonneg x a := div_nonneg (sq_nonneg _) h.le
  total x := by
    rw [← Finset.sum_div,familyParseval]
    exact div_self h.ne'
  noSignalling := by
    classical
    intro S x y b hxy
    have H := familyBorn_nonsignalling ψ U S x y b hxy
    dsimp only at H ⊢
    refine Eq.trans ?_ ((congrArg (fun z : ℝ => z / familyEnergy ψ) H).trans ?_)
    · rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : restrict S a = b <;> simp [ha]
    · rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : restrict S a = b <;> simp [ha]

variable {n : ℕ} {d : Fin n → ℕ}

theorem product_across_ns2_for_every_menu (ψ : PureState d) (c : Cut (Fin n))
    (hprod : ProductAcross ψ c.val) {X : Fin n → Type} (U : ∀ j, X j → Basis (d j)) :
    Nonempty (NS2 (fun x a => born ψ (fun j => U j (x j)) a)) := by
  classical
  obtain ⟨f,g,hfg⟩ := hprod
  have Hunit : familyEnergy f * familyEnergy g = 1 :=
    (familyEnergy_factor c.val ψ.amp f g hfg).symm.trans ψ.norm_one
  have Hf : 0 < familyEnergy f := by
    apply lt_of_le_of_ne (familyEnergy_nonneg f)
    intro E
    rw [← E,zero_mul] at Hunit
    exact zero_ne_one Hunit
  have Hg : 0 < familyEnergy g := by
    apply lt_of_le_of_ne (familyEnergy_nonneg g)
    intro E
    rw [← E,mul_zero] at Hunit
    exact zero_ne_one Hunit
  let q : Component X (fun j => Fin (d j)) c :=
    ⟨familyBornBox f (fun j => U j.val) Hf, familyBornBox g (fun j => U j.val) Hg⟩
  have hEq (x : Config X) (a : Word d) :
      born ψ (fun j => U j (x j)) a = q.prob x a := by
    change familyBorn ψ.amp (fun j => U j (x j)) a =
      (familyBorn f (fun j : c.val => U j.val (x j.val)) (restrict c.val a) / familyEnergy f) *
      (familyBorn g (fun j : (c.valᶜ : Finset (Fin n)) => U j.val (x j.val)) (restrict c.valᶜ a) /
        familyEnergy g)
    rw [familyBorn_factor c.val ψ.amp f g hfg,div_mul_div_comm,Hunit,div_one]
  refine ⟨⟨1,fun _ => c,fun _ => 1,fun _ => zero_le_one,by simp,fun _ => q,fun x a => ?_⟩⟩
  simpa using hEq x a

/-- The unconditional reverse implication of the original theorem:
a single-copy projective NS₂ violation certifies genuine entanglement. -/
theorem genuine_of_finite_projective_witness (ψ : PureState d)
    (h : HasFiniteNS2Witness ψ) : Genuine ψ := by
  intro S hS hSu hprod
  obtain ⟨m,hm,U,hU⟩ := h
  exact hU (product_across_ns2_for_every_menu ψ ⟨S,hS,hSu⟩ hprod U)

end SingleCopyGisin
#print axioms SingleCopyGisin.product_across_ns2_for_every_menu
#print axioms SingleCopyGisin.genuine_of_finite_projective_witness
