module

public import SvetlichnyCoupling

@[expose] public section

namespace SingleCopyGisin.Svetlichny
open scoped BigOperators
noncomputable section

variable {R Y B : Type} [Fintype R] [Fintype Y] [Fintype B]
variable {m n : ℕ} {d : Fin n → ℕ} {w : R → ℝ} {S : R → Vec → Prop}

structure Tiling (w : R → ℝ) (S : R → Vec → Prop) (m : ℕ)
    extends Partition w (Fin m) sizeBound where
  z : Fin m → Vec
  b : Fin m → Vec
  h : Fin m → R → ℝ
  card : (Fintype.card (Fin m) : ℝ) ≤ sizeBound
  unit : ∀ i, dot (z i) (z i) = 1
  unit_b : ∀ i, dot (b i) (b i) = 1
  orthogonal : ∀ i, dot (z i) (b i) = 0
  cap_nonneg : ∀ i r, 0 ≤ h i r
  cap_total : ∀ i, ∑ r, h i r = 1
  cap_bound : ∀ i r, h i r ≤ 2000000*w r
  cap : ∀ i r v, S r v → h i r ≠ 0 → distSq (b i) v ≤ (1/32)^2
  near : ∀ r v, S r v → distSq (z (cell r)) v ≤ (radius/10)^2
  close : ∀ r v u, S r v → S r u → ∀ i, |v i - u i| ≤ displacement
  five : ∀ i j, ∃ s : Fin 5 → Fin m,
    (∀ t, compatible (z i) (z (s t)) ∧ compatible (z (s t)) (z j)) ∧
    ∀ t v, t ≠ v → 4*radius^2 ≤ distSq (z (s t)) (z (s v))

namespace Tiling
open Coupling

theorem matched (C : Tiling w S m) {N : Y → Ensemble B}
    (D : ∀ y, Coupling w (N y) S) : Matched N := by
  classical
  intro y₀
  let E := (Fintype.equivFin (R × (Y → B))).symm
  let T := transport D E C.nonnegative C.sum
  have hs (y : Y) (u) : S (E u).1 (T.v y u) := allowed D y (E u).1 (E u).2
  have hb (f : R → ℝ) (k : ℝ) (hf : ∀ r, f r ≤ k * w r) (u) :
      spread D E f u ≤ k * T.mass u := by
    change f (E u).1 * joint D (E u).1 (E u).2 ≤ k * (w (E u).1 * joint D (E u).1 (E u).2)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hf _) (nonnegative D _ _)
  let P : Partition T.mass (Fin m) sizeBound :=
    { cell := fun u => C.cell (E u).1
      e := fun i => spread D E (C.e i)
      total := fun i => (spread_total D E _).trans (C.total i)
      support := fun i u h => by unfold spread; rw [C.support i _ h,zero_mul]
      nonneg := fun i u => mul_nonneg (C.nonneg i _) (nonnegative D _ _)
      nonnegative := T.nonneg
      sum := T.total
      norm := fun i => hb _ _ (C.norm i)
      large := C.large }
  let L : Matching T y₀ (Fin m) :=
    { toPartition := P
      z := C.z
      b := C.b
      h := fun i => spread D E (C.h i)
      card := C.card
      unit := C.unit
      unit_b := C.unit_b
      orthogonal := C.orthogonal
      cap_nonneg := fun i u => mul_nonneg (C.cap_nonneg i _) (nonnegative D _ _)
      cap_total := fun i => (spread_total D E _).trans (C.cap_total i)
      cap_bound := fun i => hb _ _ (C.cap_bound i)
      cap := fun i u h => C.cap i _ _ (hs y₀ u) (fun e => h (by unfold spread; rw [e,zero_mul]))
      near := fun y u => C.near _ _ (hs y u)
      close := fun y u => C.close _ _ _ (hs y u) (hs y₀ u) }
  exact ⟨_,_,T,L,C.five⟩

end Tiling

def Covers (V : Encoder d) (w : R → ℝ) (S : R → Vec → Prop) : Prop :=
  ∀ (B : Fin n → Type) [∀ i, Fintype (B i)] (M : ∀ i, Frame (Fin (d i)) (B i)),
    Nonempty (Coupling w (transposeBloch (compress V (productFrame M))) S)

theorem Covers.matching {V : Encoder d} (h : Covers V w S) (C : Tiling w S m) :
    ProductMatching V := by
  intro T _ B _ M
  exact C.matched fun y => Classical.choice (h B fun i => M i (y i))

end
end SingleCopyGisin.Svetlichny
