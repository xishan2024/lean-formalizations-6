module

public import ActualChain
public import Mixture
public import Charge

@[expose] public section

open scoped BigOperators
namespace SingleCopyGisin
section Global
variable {I : Type} [Fintype I] [DecidableEq I]
variable {X : I → Type}

def ghzOverride {D : I → Type} (base : Config D) (i j : I) (u : D i) (v : D j) : Config D :=
  Function.update (Function.update base i u) j v

theorem ghzJoinCut_override {D : I → Type} (base : Config D) (c : Cut I)
    (i : c.val) (j : (c.valᶜ : Finset I)) (u : D i) (v : D j) :
    ghzJoinCut c
      (joinAt i u (fun z : Apart i => base z.val.val))
      (joinAt j v (fun z : Apart j => base z.val.val)) =
        ghzOverride base i j u v := by
  have hj : (j : I) ∉ c.val := Finset.mem_compl.mp j.property
  have hji : (j : I) ≠ i := by intro h; exact hj (h.symm ▸ i.property)
  funext k
  by_cases hk : k ∈ c.val
  · have hkj : k ≠ (j : I) := by intro h; exact hj (h ▸ hk)
    simp only [ghzJoinCut, hk, dif_pos, ghzOverride, Function.update_of_ne hkj]
    by_cases hki : k = (i : I)
    · subst k
      simp [joinAt_self,Function.update_self]
    · have hs : (⟨k,hk⟩ : c.val) ≠ i := fun h => hki (congrArg Subtype.val h)
      rw [Function.update_of_ne hki]
      exact joinAt_other (D := fun z : c.val => D z) i u _ ⟨⟨k,hk⟩,hs⟩
  · simp only [ghzJoinCut, hk, dif_neg, ghzOverride]
    by_cases hkj : k = (j : I)
    · subst k
      simp [hk,joinAt_self,Function.update_self]
    · have hki : k ≠ (i : I) := by intro h; exact hk (h.symm ▸ i.property)
      have hs : (⟨k,Finset.mem_compl.mpr hk⟩ : (c.valᶜ : Finset I)) ≠ j :=
        fun h => hkj (congrArg Subtype.val h)
      rw [Function.update_of_ne hkj, Function.update_of_ne hki]
      exact joinAt_other (D := fun z : (c.valᶜ : Finset I) => D z) j v _ ⟨⟨k,Finset.mem_compl.mpr hk⟩,hs⟩

local notation "A" => (fun _ : I => Fin 2)

theorem ghzJoinCut_override_zero (c : Cut I) (i : c.val)
    (j : (c.valᶜ : Finset I)) (u v : Fin 2) :
    ghzJoinCut (D := A) c (joinAt (D := fun _ => Fin 2) i u (fun _ => 0))
      (joinAt (D := fun _ => Fin 2) j v (fun _ => 0)) =
      ghzOverride (fun _ : I => (0 : Fin 2)) i.val j.val u v :=
  ghzJoinCut_override (fun _ : I => (0 : Fin 2)) c i j u v

def ghzLabel (m k : ℕ) : Fin 2 := if k = m+2 then 1 else 0

/-- The star inequality for a common family of global experiments, independent of the hidden cut. -/
theorem ghz_global_ns2_chain {p : Config X → Config A → ℝ} (h : NS2 p)
    (a : I) (base : Config X) (m : ℕ) (s : ℕ → X a)
    (t : (j : Apart a) → ℕ → X j)
    (hs : s 0 = base a) (ht : ∀ j, t j 0 = base j)
    (hend : ∀ j, t j (m+2) = t j 0) :
    (∑ u : Fin 2, p base (Function.update (fun _ => (0 : Fin 2)) a u)) ≤
      ∑ j : Apart a, ∑ k ∈ Finset.range (m+2),
        (p (ghzOverride base a j (s k) (t j k)) (ghzOverride (fun _ => (0 : Fin 2)) a j 1 0) +
         p (ghzOverride base a j (s k) (t j (k+1)))
           (ghzOverride (fun _ => (0 : Fin 2)) a j 0 (1-ghzLabel m (k+1)))) := by
  classical
  apply ghz_mixture_chain h
  intro l
  let c := h.cut l
  obtain ⟨j,hj | hj⟩ := ghz_cut_has_partner a c
  · let i' : c.val := ⟨a,hj.1⟩
    let j' : (c.valᶜ : Finset I) := ⟨j,Finset.mem_compl.mpr hj.2⟩
    refine ⟨j,?_⟩
    have H := spectator_component_directed_chain (h.box l) i' j'
      (fun z => base z.val.val) (fun _ => 0) (fun z => base z.val.val) (fun _ => 0)
      s (t j) m (hend j)
    dsimp only at H
    simp only [ghzJoinCut_override,ghzJoinCut_override_zero] at H
    change (∑ u : Fin 2, (h.box l).prob (ghzOverride base a j (s 0) (t j 0))
        (ghzOverride (fun _ => (0 : Fin 2)) a j u 0)) ≤ _ at H
    have h0 : ghzOverride base a j (s 0) (t j 0) = base := by
      rw [hs,ht]; simp [ghzOverride,Function.update_eq_self]
    have hy (u : Fin 2) : ghzOverride (fun _ : I => (0 : Fin 2)) a j u 0 =
        Function.update (fun _ => (0 : Fin 2)) a u := by
      unfold ghzOverride
      let z : Config (fun _ : I => Fin 2) := Function.update (fun _ => 0) a u
      change Function.update z j.val 0 = z
      have hh : z j.val = 0 := Function.update_of_ne (β := fun _ : I => Fin 2) j.property u (fun _ => 0)
      calc
        _ = Function.update z j.val (z j.val) := congrArg (Function.update z j.val) hh.symm
        _ = _ := Function.update_eq_self _ _
    simpa only [i',j',h0,hy,ghzLabel] using H
  · let i' : (c.valᶜ : Finset I) := ⟨a,Finset.mem_compl.mpr hj.1⟩
    let j' : c.val := ⟨j,hj.2⟩
    refine ⟨j,?_⟩
    have H := spectator_component_directed_chain_right (h.box l) i' j'
      (fun z => base z.val.val) (fun _ => 0) (fun z => base z.val.val) (fun _ => 0)
      s (t j) m (hend j)
    dsimp only at H
    simp only [ghzJoinCut_override,ghzJoinCut_override_zero] at H
    have hswap {D : I → Type} (z : Config D) (u : D a) (v : D j) :
        ghzOverride z j a v u = ghzOverride z a j u v := by
      exact Function.update_comm j.property v u z
    change (∑ u : Fin 2, (h.box l).prob (ghzOverride base j a (t j 0) (s 0))
        (ghzOverride (fun _ => (0 : Fin 2)) j a 0 u)) ≤
      ∑ k ∈ Finset.range (m+2),
        ((h.box l).prob (ghzOverride base j a (t j k) (s k))
          (ghzOverride (fun _ => (0 : Fin 2)) j a 0 1) +
         (h.box l).prob (ghzOverride base j a (t j (k+1)) (s k))
          (ghzOverride (fun _ => (0 : Fin 2)) j a (1-ghzLabel m (k+1)) 0)) at H
    simp only [hswap] at H
    have h0 : ghzOverride base a j (s 0) (t j 0) = base := by
      rw [hs,ht]; simp [ghzOverride,Function.update_eq_self]
    have hy (u : Fin 2) : ghzOverride (fun _ : I => (0 : Fin 2)) a j u 0 =
        Function.update (fun _ => (0 : Fin 2)) a u := by
      unfold ghzOverride
      let z : Config (fun _ : I => Fin 2) := Function.update (fun _ => 0) a u
      change Function.update z j.val 0 = z
      have hh : z j.val = 0 := Function.update_of_ne (β := fun _ : I => Fin 2) j.property u (fun _ => 0)
      calc
        _ = Function.update z j.val (z j.val) := congrArg (Function.update z j.val) hh.symm
        _ = _ := Function.update_eq_self _ _
    simpa only [h0,hy,ghzLabel] using H

#print axioms ghz_global_ns2_chain
end Global
end SingleCopyGisin

