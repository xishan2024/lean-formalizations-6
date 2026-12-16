module
public import PrivateTimeOrderedInclusion
public import LocalMenus

@[expose] public section
namespace SingleCopyGisin.TimeOrdered
open scoped BigOperators
section Menu
variable {I : Type} [Fintype I] [DecidableEq I]
variable {X Y A : I → Type} [∀ i, Fintype (A i)]

def OrderedBox.pullbackMenu {o : Order I} (q : OrderedBox o X A)
    (f : ∀ i, Y i → X i) : OrderedBox o Y A where
  prob y a := q.prob (menuMap f y) a
  nonneg y a := q.nonneg _ a
  total y := q.total _
  causal := by
    intro k x y a h
    have he : restrict (o.prefix k) (menuMap f x) = restrict (o.prefix k) (menuMap f y) := by
      simp only [restrict_menuMap,h]
    exact q.causal k _ _ a he

def OrderedComponent.pullbackMenu {c : Cut I} {o : LeftOrder c} {t : RightOrder c}
    (q : OrderedComponent c o t X A) (f : ∀ i, Y i → X i) :
    OrderedComponent c o t Y A :=
  ⟨q.left.pullbackMenu (fun i : c.val => f i),
    q.right.pullbackMenu (fun i : (c.valᶜ : Finset I) => f i)⟩

def OrderInvariantK2.pullbackMenu {p : Config X → Config A → ℝ}
    (m : OrderInvariantK2 p) (f : ∀ i, Y i → X i) :
    OrderInvariantK2 (fun y a => p (menuMap f y) a) where
  contribution c y a := m.contribution c (menuMap f y) a
  mass := m.mass
  mass_total := m.mass_total
  ordered c o t := {
    count := (m.ordered c o t).count
    weight := (m.ordered c o t).weight
    weight_nonneg := (m.ordered c o t).weight_nonneg
    component := fun j => ((m.ordered c o t).component j).pullbackMenu f
    represents := fun y a => (m.ordered c o t).represents (menuMap f y) a }
  ordered_mass := m.ordered_mass
  represents := fun y a => m.represents (menuMap f y) a

end Menu
variable {n : ℕ} {d : Fin n → ℕ}
theorem ordered_for_finite_basis_menu_of_no_witness
    (ψ : PureState d) (hψ : ¬ HasFiniteOrderInvariantK2Witness ψ)
    (T : (j : Fin n) → Finset (Basis (d j))) (hT : ∀ j, (T j).Nonempty) :
    Nonempty (OrderInvariantK2 (fun (x : Config (fun j => {v : Basis (d j) // v ∈ T j})) (a : Word d) =>
      born ψ (fun j => (x j).val) a)) := by
  classical
  let e (j : Fin n) := Fintype.equivFin {v : Basis (d j) // v ∈ T j}
  have hcard (j : Fin n) : 0 < Fintype.card {v : Basis (d j) // v ∈ T j} := by
    obtain ⟨v,hv⟩ := hT j
    letI : Nonempty {v : Basis (d j) // v ∈ T j} := ⟨⟨v,hv⟩⟩
    exact Fintype.card_pos
  let B (j : Fin n) (x : Fin (Fintype.card {v : Basis (d j) // v ∈ T j})) := ((e j).symm x).val
  have H : Nonempty (OrderInvariantK2 (fun (x : Config (fun j => Fin
      (Fintype.card {v : Basis (d j) // v ∈ T j}))) (a : Word d) =>
      born ψ (fun j => B j (x j)) a)) := by
    by_contra h
    exact hψ ⟨_,hcard,B,h⟩
  obtain ⟨M⟩ := H
  refine ⟨?_⟩
  convert M.pullbackMenu (fun j (v : {v : Basis (d j) // v ∈ T j}) => e j v) using 1
  funext x a
  simp [menuMap,B]


end SingleCopyGisin.TimeOrdered
