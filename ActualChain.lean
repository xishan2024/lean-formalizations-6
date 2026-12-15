module

public import Spectator
public import DirectedChain

@[expose] public section

open scoped BigOperators
namespace SingleCopyGisin

section ActualChain
variable {I : Type} [Fintype I] [DecidableEq I]
variable {X : I → Type}
local notation "A" => (fun _ : I => Fin 2)

/-- Rejoin settings or outcomes of both cut groups as an ordinary global event. -/
def ghzJoinCut {D : I → Type} (c : Cut I)
    (l : (i : c.val) → D i) (r : (i : (c.valᶜ : Finset I)) → D i) : Config D :=
  fun i => if hi : i ∈ c.val then l ⟨i,hi⟩ else r ⟨i,Finset.mem_compl.mpr hi⟩

@[simp] theorem ghzJoinCut_left {D : I → Type} (c : Cut I)
    (l : (i : c.val) → D i) (r : (i : (c.valᶜ : Finset I)) → D i) :
    restrict c.val (ghzJoinCut c l r) = l := by
  funext i
  simp [restrict, ghzJoinCut,i.property]

@[simp] theorem ghzJoinCut_right {D : I → Type} (c : Cut I)
    (l : (i : c.val) → D i) (r : (i : (c.valᶜ : Finset I)) → D i) :
    restrict c.valᶜ (ghzJoinCut c l r) = r := by
  funext i
  have h := Finset.mem_compl.mp i.property
  simp [restrict, ghzJoinCut,h]

/-- Directed chain for actual global probabilities of a split component.
    The initial event sums over all center outcomes; spectators are fixed. -/
theorem spectator_component_directed_chain {c : Cut I} (P : Component X A c)
    (i : c.val) (j : (c.valᶜ : Finset I))
    (xl : (u : Apart i) → X u) (al : (u : Apart i) → A u)
    (xr : (u : Apart j) → X u) (ar : (u : Apart j) → A u)
    (s : ℕ → X i) (t : ℕ → X j) (m : ℕ)
    (hend : t (m+2) = t 0) :
    let x (u : X i) (v : X j) := ghzJoinCut c (joinAt i u xl) (joinAt j v xr)
    let y (u v : Fin 2) := ghzJoinCut (D := A) c (joinAt (D := fun _ => Fin 2) i u al) (joinAt (D := fun _ => Fin 2) j v ar)
    let label (k : ℕ) : Fin 2 := if k = m+2 then 1 else 0
    (∑ u : Fin 2, P.prob (x (s 0) (t 0)) (y u 0)) ≤
    ∑ k ∈ Finset.range (m+2), (P.prob (x (s k) (t k)) (y 1 0) +
      P.prob (x (s k) (t (k+1))) (y 0 (1-label (k+1)))) := by
  classical
  dsimp only
  let x (u : X i) (v : X j) := ghzJoinCut c (joinAt i u xl) (joinAt j v xr)
  let y (u v : Fin 2) := ghzJoinCut (D := A) c (joinAt (D := fun _ => Fin 2) i u al) (joinAt (D := fun _ => Fin 2) j v ar)
  let label (k : ℕ) : Fin 2 := if k = m+2 then 1 else 0
  change (∑ u : Fin 2, P.prob (x (s 0) (t 0)) (y u 0)) ≤
    ∑ k ∈ Finset.range (m+2), (P.prob (x (s k) (t k)) (y 1 0) +
      P.prob (x (s k) (t (k+1))) (y 0 (1-label (k+1))))
  let M := (∑ u : Fin 2, spectatorSlice P.left i xl al (s 0) u) *
       (∑ v : Fin 2, spectatorSlice P.right j xr ar (t 0) v)
  let L := spectatorResponse P.left i xl al (s 0) 0
  let R := spectatorResponse P.right j xr ar (t 0) 0
  have hM : 0 ≤ M := mul_nonneg (Finset.sum_nonneg fun u _ => spectatorSlice_nonneg P.left i xl al (s 0) u)
    (Finset.sum_nonneg fun u _ => spectatorSlice_nonneg P.right j xr ar (t 0) u)
  have hL (z u) : 0 ≤ L z u := spectatorResponse_nonneg _ _ _ _ _ _ _ _
  have hR (z u) : 0 ≤ R z u := spectatorResponse_nonneg _ _ _ _ _ _ _ _
  have hLc (z) : L z 0 + L z 1 = 1 := by
    simpa only [Fin.sum_univ_two] using spectatorResponse_normalized P.left i xl al (s 0) z 0
  have hRc (z) : R z 0 + R z 1 = 1 := by
    simpa only [Fin.sum_univ_two] using spectatorResponse_normalized P.right j xr ar (t 0) z 0
  have hfactor (v w u z) : P.prob (x v w) (y u z) = M * (L v u * R w z) := by
    apply spectator_component_pair_factor P i j xl al xr ar (s 0) v (t 0) w (0 : Fin 2) u (0 : Fin 2) z
      <;> simp [x,y]
  let b (k) := R (t k) (label k)
  let a (k) := L (s k) 0
  have hroot : label 0 = 0 := by simp [label]
  have hflip (k) : R (t k) (1-label k) = 1-b k := by
    by_cases hh : k = m+2
    · simp only [b,label,hh,if_true,sub_self]
      linarith [hRc (t (m+2))]
    · simp only [b,label,hh,if_false,sub_zero]
      linarith [hRc (t k)]
  have hb0 (k) : 0 ≤ b k := hR _ _
  have hb1 (k) : b k ≤ 1 := by rw [← sub_nonneg,← hflip]; exact hR _ _
  have ha0 (k) : 0 ≤ a k := hL _ _
  have ha1 (k) : a k ≤ 1 := by dsimp [a]; linarith [hLc (s k),hL (s k) 1]
  have hclose : b (m+2) = 1-b 0 := by
    simp only [b,label,if_true,hend,hroot]
    linarith [hRc (t 0)]
  have hleft : (∑ u : Fin 2, P.prob (x (s 0) (t 0)) (y u 0)) = M * b 0 := by
    simp only [Fin.sum_univ_two,hfactor,b,hroot]
    linear_combination M * R (t 0) 0 * hLc (s 0)
  rw [hleft]
  have hh := mul_le_mul_of_nonneg_left (ghz_directed_chain b a m hb0 hb1 ha0 ha1 hclose) hM
  rw [Finset.mul_sum] at hh
  refine hh.trans (Finset.sum_le_sum fun k hk => ?_)
  rw [hfactor,hfactor,hflip]
  have hk' : label k = 0 := by
    have hlt := Finset.mem_range.mp hk
    simp [label,ne_of_lt hlt]
  have ha' : L (s k) 1 = 1-a k := by dsimp [a]; linarith [hLc (s k)]
  have hb' : b k = R (t k) 0 := by simp [b,hk']
  rw [ha',hb',show a k = L (s k) 0 from rfl]
  ring_nf
  rfl

theorem spectator_component_directed_chain_right {c : Cut I} (P : Component X A c)
    (i : (c.valᶜ : Finset I)) (j : c.val)
    (xl : (u : Apart i) → X u) (al : (u : Apart i) → A u)
    (xr : (u : Apart j) → X u) (ar : (u : Apart j) → A u)
    (s : ℕ → X i) (t : ℕ → X j) (m : ℕ)
    (hend : t (m+2) = t 0) :
    let x (u : X i) (v : X j) := ghzJoinCut c (joinAt j v xr) (joinAt i u xl)
    let y (u v : Fin 2) := ghzJoinCut (D := A) c (joinAt (D := fun _ => Fin 2) j v ar) (joinAt (D := fun _ => Fin 2) i u al)
    let label (k : ℕ) : Fin 2 := if k = m+2 then 1 else 0
    (∑ u : Fin 2, P.prob (x (s 0) (t 0)) (y u 0)) ≤
    ∑ k ∈ Finset.range (m+2), (P.prob (x (s k) (t k)) (y 1 0) +
      P.prob (x (s k) (t (k+1))) (y 0 (1-label (k+1)))) := by
  classical
  dsimp only
  let x (u : X i) (v : X j) := ghzJoinCut c (joinAt j v xr) (joinAt i u xl)
  let y (u v : Fin 2) := ghzJoinCut (D := A) c (joinAt (D := fun _ => Fin 2) j v ar) (joinAt (D := fun _ => Fin 2) i u al)
  let label (k : ℕ) : Fin 2 := if k = m+2 then 1 else 0
  change (∑ u : Fin 2, P.prob (x (s 0) (t 0)) (y u 0)) ≤
    ∑ k ∈ Finset.range (m+2), (P.prob (x (s k) (t k)) (y 1 0) +
      P.prob (x (s k) (t (k+1))) (y 0 (1-label (k+1))))
  let M := (∑ u : Fin 2, spectatorSlice P.right i xl al (s 0) u) *
       (∑ v : Fin 2, spectatorSlice P.left j xr ar (t 0) v)
  let L := spectatorResponse P.right i xl al (s 0) 0
  let R := spectatorResponse P.left j xr ar (t 0) 0
  have hM : 0 ≤ M := mul_nonneg (Finset.sum_nonneg fun u _ => spectatorSlice_nonneg P.right i xl al (s 0) u)
    (Finset.sum_nonneg fun u _ => spectatorSlice_nonneg P.left j xr ar (t 0) u)
  have hL (z u) : 0 ≤ L z u := spectatorResponse_nonneg _ _ _ _ _ _ _ _
  have hR (z u) : 0 ≤ R z u := spectatorResponse_nonneg _ _ _ _ _ _ _ _
  have hLc (z) : L z 0 + L z 1 = 1 := by
    simpa only [Fin.sum_univ_two] using spectatorResponse_normalized P.right i xl al (s 0) z 0
  have hRc (z) : R z 0 + R z 1 = 1 := by
    simpa only [Fin.sum_univ_two] using spectatorResponse_normalized P.left j xr ar (t 0) z 0
  have hfactor (v w u z) : P.prob (x v w) (y u z) = M * (L v u * R w z) := by
    have h := spectator_component_pair_factor P j i xr ar xl al (t 0) w (s 0) v
      (0 : Fin 2) z (0 : Fin 2) u (x v w) (y u z) (by simp [x]) (by simp [x])
      (by simp [y]) (by simp [y])
    simpa only [M,L,R,mul_comm] using h
  let b (k) := R (t k) (label k)
  let a (k) := L (s k) 0
  have hroot : label 0 = 0 := by simp [label]
  have hflip (k) : R (t k) (1-label k) = 1-b k := by
    by_cases hh : k = m+2
    · simp only [b,label,hh,if_true,sub_self]
      linarith [hRc (t (m+2))]
    · simp only [b,label,hh,if_false,sub_zero]
      linarith [hRc (t k)]
  have hb0 (k) : 0 ≤ b k := hR _ _
  have hb1 (k) : b k ≤ 1 := by rw [← sub_nonneg,← hflip]; exact hR _ _
  have ha0 (k) : 0 ≤ a k := hL _ _
  have ha1 (k) : a k ≤ 1 := by dsimp [a]; linarith [hLc (s k),hL (s k) 1]
  have hclose : b (m+2) = 1-b 0 := by
    simp only [b,label,if_true,hend,hroot]
    linarith [hRc (t 0)]
  have hleft : (∑ u : Fin 2, P.prob (x (s 0) (t 0)) (y u 0)) = M * b 0 := by
    simp only [Fin.sum_univ_two,hfactor,b,hroot]
    linear_combination M * R (t 0) 0 * hLc (s 0)
  rw [hleft]
  have hh := mul_le_mul_of_nonneg_left (ghz_directed_chain b a m hb0 hb1 ha0 ha1 hclose) hM
  rw [Finset.mul_sum] at hh
  refine hh.trans (Finset.sum_le_sum fun k hk => ?_)
  rw [hfactor,hfactor,hflip]
  have hk' : label k = 0 := by
    have hlt := Finset.mem_range.mp hk
    simp [label,ne_of_lt hlt]
  have ha' : L (s k) 1 = 1-a k := by dsimp [a]; linarith [hLc (s k)]
  have hb' : b k = R (t k) 0 := by simp [b,hk']
  rw [ha',hb',show a k = L (s k) 0 from rfl]
  ring_nf
  rfl

#print axioms spectator_component_directed_chain
#print axioms spectator_component_directed_chain_right
end ActualChain
end SingleCopyGisin

