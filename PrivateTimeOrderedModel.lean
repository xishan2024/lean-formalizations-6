module

public import Coarsening
public import Mathlib.Data.Finset.Dedup

@[expose] public section

namespace SingleCopyGisin.TimeOrdered
open scoped BigOperators

variable {I : Type} [Fintype I] [DecidableEq I]

/-- An order lists every observer once. -/
structure Order (I : Type) [Fintype I] where
  observers : List I
  nodup : observers.Nodup
  complete : ∀ i : I, i ∈ observers

def Order.prefix (o : Order I) (k : ℕ) : Finset I :=
  (o.observers.take k).toFinset

theorem Order.exists_prefix (s : Finset I) : ∃ o : Order I, ∃ k, o.prefix k = s := by
  classical
  let o : Order I := {
    observers := s.toList ++ sᶜ.toList
    nodup := by
      rw [List.nodup_append]
      exact ⟨Finset.nodup_toList _, Finset.nodup_toList _, by
        simp only [Finset.mem_toList, Finset.mem_compl]
        exact fun a ha b hb he => hb (he ▸ ha)⟩
    complete := fun i => by simp [em (i ∈ s)] }
  refine ⟨o,s.toList.length,?_⟩
  simp [Order.prefix, o]

variable {X A : I → Type} [∀ i, Fintype (A i)]

/-- The probability of a specified partial outcome. -/
noncomputable def marg (s : Finset I) (p : Config X → Config A → ℝ) (x : Config X)
    (b : (i : s) → A i) : ℝ := by
  classical
  exact ∑ a, if restrict s a = b then p x a else 0

/-- At fixed hidden variable, the first k outcomes do not depend
on the settings of observers later than those k. -/
def PrefixCausal (o : Order I) (p : Config X → Config A → ℝ) : Prop :=
  ∀ (k : ℕ) (x y : Config X) (b : (i : o.prefix k) → A i),
    restrict (o.prefix k) x = restrict (o.prefix k) y →
      marg (o.prefix k) p x b = marg (o.prefix k) p y b

structure OrderedBox (o : Order I) (X A : I → Type) [∀ i, Fintype (A i)] where
  prob : Config X → Config A → ℝ
  nonneg : ∀ x a, 0 ≤ prob x a
  total : ∀ x, ∑ a : Config A, prob x a = 1
  causal : PrefixCausal o prob

def OrderedBox.ofBox (o : Order I) (p : Box X A) : OrderedBox o X A :=
  ⟨p.prob, p.nonneg, p.total, fun k x y a h => p.noSignalling (o.prefix k) x y a h⟩

abbrev LeftOrder (c : Cut I) := Order c.val
abbrev RightOrder (c : Cut I) := Order (c.valᶜ : Finset I)

structure OrderedComponent (c : Cut I) (o : LeftOrder c) (t : RightOrder c)
    (X A : I → Type) [∀ i, Fintype (A i)] where
  left : OrderedBox o (fun i : c.val => X i) (fun i : c.val => A i)
  right : OrderedBox t (fun i : (c.valᶜ : Finset I) => X i)
    (fun i : (c.valᶜ : Finset I) => A i)

def OrderedComponent.ofComponent {c : Cut I} (o : LeftOrder c) (t : RightOrder c)
    (p : Component X A c) : OrderedComponent c o t X A :=
  ⟨OrderedBox.ofBox o p.left, OrderedBox.ofBox t p.right⟩

def OrderedComponent.prob {c : Cut I} {o : LeftOrder c} {t : RightOrder c}
    (q : OrderedComponent c o t X A) (x : Config X) (a : Config A) : ℝ :=
  q.left.prob (restrict c.val x) (restrict c.val a) *
    q.right.prob (restrict c.valᶜ x) (restrict c.valᶜ a)

/-- For a fixed pair of orders, one cut's (possibly subnormalized)
contribution is a finite weighted mixture of ordered products. -/
structure OrderedCutDecomposition (c : Cut I) (o : LeftOrder c) (t : RightOrder c)
    (P : Config X → Config A → ℝ) where
  count : ℕ
  weight : Fin count → ℝ
  weight_nonneg : ∀ k, 0 ≤ weight k
  component : Fin count → OrderedComponent c o t X A
  represents : ∀ x a, P x a = ∑ k, weight k * (component k).prob x a

/-- K₂ with the same weighted cut contribution for every pair of local
orders, as in (A1). Hidden weights and factors may vary with the orders.
The model does not assert nonsignalling of individual factors. -/
structure OrderInvariantK2 (P : Config X → Config A → ℝ) where
  contribution : Cut I → Config X → Config A → ℝ
  mass : Cut I → ℝ
  mass_total : ∑ c, mass c = 1
  ordered : ∀ c (o : LeftOrder c) (t : RightOrder c),
    OrderedCutDecomposition c o t (contribution c)
  ordered_mass : ∀ c o t, ∑ k, (ordered c o t).weight k = mass c
  represents : ∀ x a, P x a = ∑ c, contribution c x a

/-- Prefix laws agree when the first k observer identities and their order
agree. Comparing partial outcomes by the same enumerated subset avoids
attaching any semantics to the unused suffix. -/
def PrefixOrderIndependence (q : ∀ o : Order I, OrderedBox o X A) : Prop :=
  ∀ (o t : Order I) (k : ℕ) (s : Finset I),
    o.observers.take k = t.observers.take k → s = o.prefix k →
    ∀ x (a : (i : s) → A i), marg s (q o).prob x a = marg s (q t).prob x a

/-- T₂ version at one cut: common weights; each factor is an ordered
response family whose prefix laws are unchanged by the suffix order. -/
structure UniversalOrderedDecomposition (c : Cut I) (P : Config X → Config A → ℝ) where
  count : ℕ
  weight : Fin count → ℝ
  weight_nonneg : ∀ k, 0 ≤ weight k
  left : ∀ k (o : LeftOrder c), OrderedBox o (fun i : c.val => X i) (fun i : c.val => A i)
  right : ∀ k (t : RightOrder c),
    OrderedBox t (fun i : (c.valᶜ : Finset I) => X i) (fun i : (c.valᶜ : Finset I) => A i)
  left_prefix : ∀ k, PrefixOrderIndependence (left k)
  right_prefix : ∀ k, PrefixOrderIndependence (right k)
  represents : ∀ o t x a, P x a = ∑ k, weight k *
    ((OrderedComponent.mk (left k o) (right k t)).prob x a)

structure OrderInvariantT2 (P : Config X → Config A → ℝ) where
  contribution : Cut I → Config X → Config A → ℝ
  mass : Cut I → ℝ
  mass_total : ∑ c, mass c = 1
  ordered : ∀ c, UniversalOrderedDecomposition c (contribution c)
  ordered_mass : ∀ c, ∑ k, (ordered c).weight k = mass c
  represents : ∀ x a, P x a = ∑ c, contribution c x a

def OrderInvariantT2.toK2 {P : Config X → Config A → ℝ}
    (m : OrderInvariantT2 P) : OrderInvariantK2 P where
  contribution := m.contribution
  mass := m.mass
  mass_total := m.mass_total
  ordered c o t := {
    count := (m.ordered c).count
    weight := (m.ordered c).weight
    weight_nonneg := (m.ordered c).weight_nonneg
    component := fun k => ⟨(m.ordered c).left k o, (m.ordered c).right k t⟩
    represents := (m.ordered c).represents o t }
  ordered_mass := fun c _ _ => m.ordered_mass c
  represents := m.represents

end SingleCopyGisin.TimeOrdered
