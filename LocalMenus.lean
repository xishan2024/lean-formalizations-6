module

public import SingleCopyGisin

@[expose] public section

namespace SingleCopyGisin
open scoped BigOperators
section MenuPullback
variable {I : Type} [Fintype I] [DecidableEq I]
variable {X Y A : I → Type} [∀ i, Fintype (A i)]

def menuMap (f : ∀ i, Y i → X i) (y : Config Y) : Config X := fun i => f i (y i)

theorem restrict_menuMap (f : ∀ i, Y i → X i) (s : Finset I) (y : Config Y) :
    restrict s (menuMap f y) = menuMap (fun i : s => f i) (restrict s y) := rfl

def Box.pullbackMenu (q : Box X A) (f : ∀ i, Y i → X i) : Box Y A where
  prob y a := q.prob (menuMap f y) a
  nonneg y a := q.nonneg _ a
  total y := q.total _
  noSignalling := by
    classical
    intro s x y a h
    apply q.noSignalling s (menuMap f x) (menuMap f y) a
    simp only [restrict_menuMap,h]

def Component.pullbackMenu {c : Cut I} (q : Component X A c) (f : ∀ i, Y i → X i) :
    Component Y A c :=
  ⟨q.left.pullbackMenu (fun i : c.val => f i),
    q.right.pullbackMenu (fun i : (c.valᶜ : Finset I) => f i)⟩

@[simp] theorem Component.prob_pullbackMenu {c : Cut I} (q : Component X A c)
    (f : ∀ i, Y i → X i) (y : Config Y) (a : Config A) :
    (q.pullbackMenu f).prob y a = q.prob (menuMap f y) a := rfl

def NS2.pullbackMenu {p : Config X → Config A → ℝ} (m : NS2 p) (f : ∀ i, Y i → X i) :
    NS2 (fun (y : Config Y) a => p (menuMap f y) a) where
  count := m.count
  cut := m.cut
  weight := m.weight
  weight_nonneg := m.weight_nonneg
  weight_total := m.weight_total
  box j := (m.box j).pullbackMenu f
  decomposes y a := by simpa only [Component.prob_pullbackMenu] using m.decomposes (menuMap f y) a

end MenuPullback

/-- Any finite set of joint tests can be put in a single finite local menu;
the choices remain independent in the resulting experiment. -/
theorem finite_menu_contains_joint_tests {n : ℕ} {d : Fin n → ℕ} {J : Type}
    [Fintype J] [Nonempty J] (test : J → (i : Fin n) → Basis (d i)) :
    ∃ (m : ℕ), 0 < m ∧ ∃ menu : (i : Fin n) → Fin m → Basis (d i),
      ∀ j, ∃ x : Fin n → Fin m, ∀ i, menu i (x i) = test j i := by
  classical
  let e := Fintype.equivFin J
  refine ⟨Fintype.card J,Fintype.card_pos,fun i x => test (e.symm x) i,fun j => ?_⟩
  exact ⟨fun _ => e j,fun i => by simp⟩

#print axioms NS2.pullbackMenu
#print axioms finite_menu_contains_joint_tests
end SingleCopyGisin
