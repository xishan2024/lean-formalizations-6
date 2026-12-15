module

public import RankVaryingMenu

@[expose] public section

namespace SingleCopyGisin
open scoped BigOperators
variable {n : ℕ} {d : Fin n → ℕ}

/-- For a finite menu of actual bases, identical physical settings use one
label. Any continued occurrence of that basis has the same response in the
same hidden model, including across a chain endpoint and a witness setting. -/
theorem ns2_for_finite_basis_menu_of_no_witness
    (ψ : PureState d) (hψ : ¬ HasFiniteNS2Witness ψ)
    (T : (j : Fin n) → Finset (Basis (d j))) (hT : ∀ j, (T j).Nonempty) :
    Nonempty (NS2 (fun (x : Config (fun j => {v : Basis (d j) // v ∈ T j})) (a : Word d) =>
      born ψ (fun j => (x j).val) a)) := by
  classical
  let e (j : Fin n) := Fintype.equivFin {v : Basis (d j) // v ∈ T j}
  have hcard (j : Fin n) : 0 < Fintype.card {v : Basis (d j) // v ∈ T j} := by
    obtain ⟨v,hv⟩ := hT j
    letI : Nonempty {v : Basis (d j) // v ∈ T j} := ⟨⟨v,hv⟩⟩
    exact Fintype.card_pos
  let B (j : Fin n) (x : Fin (Fintype.card {v : Basis (d j) // v ∈ T j})) := ((e j).symm x).val
  have H : Nonempty (NS2 (fun (x : Config (fun j => Fin
      (Fintype.card {v : Basis (d j) // v ∈ T j}))) (a : Word d) =>
      born ψ (fun j => B j (x j)) a)) := by
    by_contra h
    exact hψ ⟨_,hcard,B,h⟩
  obtain ⟨M⟩ := H
  refine ⟨?_⟩
  convert M.pullbackMenu (fun j (v : {v : Basis (d j) // v ∈ T j}) => e j v) using 1
  funext x a
  simp [menuMap,B]

/-- Every named finite test suite and every lower-party witness insert into
the same set of settings without duplicating labels for the same basis. -/
theorem ns2_common_menu_for_test_suites
    (ψ : PureState d) (hψ : ¬ HasFiniteNS2Witness ψ)
    {S : Type} [Fintype S] [Nonempty S]
    (count : S → Fin n → ℕ) (hcount : ∀ s j, 0 < count s j)
    (B : (s : S) → (j : Fin n) → Fin (count s j) → Basis (d j)) :
    ∃ (T : (j : Fin n) → Finset (Basis (d j)))
      (_ : ∀ s j (v : Fin (count s j)), B s j v ∈ T j),
      Nonempty (NS2 (fun (x : Config (fun j => {v : Basis (d j) // v ∈ T j})) (a : Word d) =>
        born ψ (fun j => (x j).val) a)) := by
  classical
  let T (j : Fin n) : Finset (Basis (d j)) :=
    Finset.univ.biUnion (fun s : S => Finset.univ.image (B s j))
  have mem (s : S) (j : Fin n) (v : Fin (count s j)) : B s j v ∈ T j := by
    exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  refine ⟨T,mem,ns2_for_finite_basis_menu_of_no_witness ψ hψ T ?_⟩
  intro j
  let s := Classical.choice (inferInstance : Nonempty S)
  exact ⟨B s j ⟨0,hcount s j⟩, mem s j ⟨0,hcount s j⟩⟩

end SingleCopyGisin
#print axioms SingleCopyGisin.ns2_common_menu_for_test_suites
