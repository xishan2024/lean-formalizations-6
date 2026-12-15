module

public import CompatibleChain
public import Spectator

@[expose] public section

namespace SingleCopyGisin
open scoped BigOperators
variable {I : Type} [Fintype I] [DecidableEq I]
variable {X A : I → Type} [∀ i, Fintype (A i)]

def replaceSite {D : I → Type} (x : Config D) (i : I) (u : D i) : Config D :=
  joinAt i u (fun j => x j)

@[simp] theorem replaceSite_self {D : I → Type} (x : Config D) (i : I) (u : D i) :
    replaceSite x i u i = u := joinAt_self ..

@[simp] theorem replaceSite_ne {D : I → Type} (x : Config D) (i : I) (u : D i)
    (j : I) (h : j ≠ i) : replaceSite x i u j = x j := joinAt_other i u _ ⟨j,h⟩

theorem OpenEvent.mass_eq_sum (e : OpenEvent X A) (p : Config X → Config A → ℝ) :
    e.mass p = ∑ u : A e.active, p e.input (replaceSite e.outcome e.active u) := by
  classical
  unfold OpenEvent.mass
  rw [← (Equiv.piSplitAt e.active A).symm.sum_comp, Fintype.sum_prod_type]
  change (∑ u : A e.active, ∑ v : (j : Apart e.active) → A j,
    if restrict ({e.active}ᶜ : Finset I) (joinAt e.active u v) =
      restrict ({e.active}ᶜ : Finset I) e.outcome then p e.input (joinAt e.active u v)
      else 0) = _
  apply Finset.sum_congr rfl
  intro u _
  have H (v : (j : Apart e.active) → A j) :
      restrict ({e.active}ᶜ : Finset I) (joinAt e.active u v) =
      restrict ({e.active}ᶜ : Finset I) e.outcome ↔ v = (fun j : Apart e.active => e.outcome j) := by
    constructor
    · intro h; funext j
      have hj : j.val ∈ ({e.active}ᶜ : Finset I) := by simpa using j.property
      have H := congrFun h ⟨j.val,hj⟩
      exact (joinAt_other e.active u v j).symm.trans H
    · rintro rfl; funext j
      have hj : j.val ≠ e.active := fun h => Finset.mem_compl.mp j.property (Finset.mem_singleton.mpr h)
      exact joinAt_other e.active u _ ⟨j.val,hj⟩
  simp_rw [H]
  simp [replaceSite,Finset.sum_ite_eq']

/-- Coincidence of the fixed spectators turns both open events into the same
full event, whenever the two quantum mismatch fibers vanish. -/
theorem open_event_swap_of_exact_correlation
    (p q : Config X → Config A → ℝ) (x : Config X) (y : Config A) (a b : I)
    (hq : ∀ u, 0 ≤ q x u) (hdom : ∀ u, q x u ≤ p x u)
    (ha : ∀ u : A a, u ≠ y a → p x (replaceSite y a u) = 0)
    (hb : ∀ v : A b, v ≠ y b → p x (replaceSite y b v) = 0) :
    (⟨a,x,y⟩ : OpenEvent X A).mass q = (⟨b,x,y⟩ : OpenEvent X A).mass q := by
  classical
  simp only [OpenEvent.mass_eq_sum]
  have H (i : I) (hi : ∀ u : A i, u ≠ y i → p x (replaceSite y i u) = 0) :
      (∑ u : A i, q x (replaceSite y i u)) = q x y := by
    rw [Finset.sum_eq_single (y i)]
    · congr 1; funext j
      by_cases hj : j = i
      · subst j; simp
      · simp [hj]
    · intro u _ hu
      exact le_antisymm ((hdom _).trans_eq (hi u hu)) (hq _)
    · simp
  exact (H a ha).trans (H b hb).symm

theorem restrict_replaceSite_mem {D : I → Type} {S : Finset I} (x : Config D) {i : I}
    (hi : i ∈ S) (u : D i) :
    restrict S (replaceSite x i u) = replaceSite (restrict S x) (⟨i,hi⟩ : S) u := by
  funext j
  by_cases hj : j.val = i
  · have hj' : j = ⟨i,hi⟩ := Subtype.ext hj
    subst j
    simp [restrict]
  · have hj' : j ≠ (⟨i,hi⟩ : S) := fun h => hj (congrArg Subtype.val h)
    change replaceSite x i u j.val = replaceSite (restrict S x) ⟨i,hi⟩ u j
    rw [replaceSite_ne _ _ _ _ hj, replaceSite_ne _ _ _ _ hj']
    rfl

theorem restrict_replaceSite_notMem {D : I → Type} {S : Finset I} (x : Config D) {i : I}
    (hi : i ∉ S) (u : D i) :
    restrict S (replaceSite x i u) = restrict S x := by
  funext j
  exact replaceSite_ne x i u j (fun h => hi (h ▸ j.property))

theorem component_open_mass_replace_setting {c : Cut I} (Q : Component X A c)
    (x : Config X) (y : Config A) (i : I) (s t : X i) :
    (⟨i,replaceSite x i s,y⟩ : OpenEvent X A).mass Q.prob =
    (⟨i,replaceSite x i t,y⟩ : OpenEvent X A).mass Q.prob := by
  classical
  simp only [OpenEvent.mass_eq_sum, Component.prob]
  by_cases h : i ∈ c.val
  · have hc : i ∉ (c.valᶜ : Finset I) := fun hn => Finset.mem_compl.mp hn h
    simp_rw [restrict_replaceSite_mem _ h, restrict_replaceSite_notMem _ hc, ← Finset.sum_mul]
    rw [show (∑ u : A i, Q.left.prob (replaceSite (restrict c.val x) ⟨i,h⟩ s)
            (replaceSite (restrict c.val y) ⟨i,h⟩ u)) =
        (∑ u : A i, Q.left.prob (replaceSite (restrict c.val x) ⟨i,h⟩ t)
            (replaceSite (restrict c.val y) ⟨i,h⟩ u)) from
      spectatorSlice_total_independent Q.left (⟨i,h⟩ : c.val)
        (fun j => x j.val.val) (fun j => y j.val.val) s t (y i)]
  · have hc : i ∈ (c.valᶜ : Finset I) := Finset.mem_compl.mpr h
    simp_rw [restrict_replaceSite_notMem _ h, restrict_replaceSite_mem _ hc, ← Finset.mul_sum]
    rw [show (∑ u : A i, Q.right.prob (replaceSite (restrict c.valᶜ x) ⟨i,hc⟩ s)
            (replaceSite (restrict c.valᶜ y) ⟨i,hc⟩ u)) =
        (∑ u : A i, Q.right.prob (replaceSite (restrict c.valᶜ x) ⟨i,hc⟩ t)
            (replaceSite (restrict c.valᶜ y) ⟨i,hc⟩ u)) from
      spectatorSlice_total_independent Q.right (⟨i,hc⟩ : (c.valᶜ : Finset I))
        (fun j => x j.val.val) (fun j => y j.val.val) s t (y i)]

theorem replaceSite_ident {D : I → Type} (z : Config D) (i : I) :
    replaceSite z i (z i) = z := by
  funext j
  by_cases hj : j = i
  · subst j; simp
  · simp [hj]

theorem OpenEvent.mass_eq_binary (e : OpenEvent X (fun _ : I => Fin 2))
    (q : Config X → Config (fun _ : I => Fin 2) → ℝ) (u : Fin 2) :
    e.mass q = q e.input (replaceSite e.outcome e.active u) +
      q e.input (replaceSite e.outcome e.active (1-u)) := by
  fin_cases u <;> rw [OpenEvent.mass_eq_sum,Fin.sum_univ_two] <;> simp [add_comm]

theorem cut_open_mass_replace_setting {p : Config X → Config A → ℝ} (M : NS2 p)
    (c : Cut I) (x : Config X) (y : Config A) (i : I) (u v : X i) :
    (⟨i,replaceSite x i u,y⟩ : OpenEvent X A).mass (M.cutWeight c) =
    (⟨i,replaceSite x i v,y⟩ : OpenEvent X A).mass (M.cutWeight c) := by
  classical
  simp only [OpenEvent.mass_eq_sum, NS2.cutWeight]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := A i))]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : M.cut k = c
  · simp only [hk,if_true,← Finset.mul_sum]
    congr 1
    simpa only [OpenEvent.mass_eq_sum] using component_open_mass_replace_setting (M.box k) x y i u v
  · simp [hk]

end SingleCopyGisin
