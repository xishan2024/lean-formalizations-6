module

public import SvetlichnyBorn

@[expose] public section

namespace SingleCopyGisin.Svetlichny
open scoped BigOperators
noncomputable section

variable {n : ℕ} {d : Fin n → ℕ}

def det (R : Word d → Fin 2 → ℂ) (z w : Word d) : ℂ :=
  R z 0 * R w 1 - R z 1 * R w 0

theorem minor_of_product (V : Encoder d) {S : Finset (Fin (n+1))}
    (h : ProductAcross (encoded V) S) (z w : Word d)
    (hw : ∀ i, (i.succ ∈ S ↔ (0 : Fin (n+1)) ∈ S) → z i = w i) : det V.row z w = 0 := by
  classical
  obtain ⟨u,v,h⟩ := h
  let W := fun (a : Fin 2) (x : Word d) => splitWord d (a,x)
  let l := fun (a : Fin 2) (x : Word d) => restrict S (W a x)
  let r := fun (a : Fin 2) (x : Word d) => restrict Sᶜ (W a x)
  have he (a : Fin 2) (x : Word d) :
      V.row x a = u (l a x) * v (r a x) * (Real.sqrt 2 : ℂ) := by
    have e := h (splitWord d (a,x))
    simp only [encoded,Equiv.symm_apply_apply] at e
    exact (div_eq_iff (by norm_num : (Real.sqrt 2 : ℂ) ≠ 0)).mp e
  unfold det
  simp only [he]
  by_cases hs : (0 : Fin (n+1)) ∈ S
  · have hl (a : Fin 2) : l a z = l a w := by
      funext ⟨i,hi⟩
      cases i using Fin.cases with
      | zero => rfl
      | succ i => exact hw i (iff_of_true hi hs)
    have hr (x : Word d) : r 0 x = r 1 x := by
      funext ⟨i,hi⟩
      cases i using Fin.cases with
      | zero => exact (Finset.mem_compl.mp hi hs).elim
      | succ i => rfl
    rw [hl,hl,hr,hr]
    ring
  · have hr (a : Fin 2) : r a z = r a w := by
      funext ⟨i,hi⟩
      cases i using Fin.cases with
      | zero => rfl
      | succ i => exact hw i (iff_of_false (Finset.mem_compl.mp hi) hs)
    have hl (x : Word d) : l 0 x = l 1 x := by
      funext ⟨i,hi⟩
      cases i using Fin.cases with
      | zero => exact (hs hi).elim
      | succ i => rfl
    rw [hr,hr,hl,hl]
    ring

theorem genuine_of_minors (V : Encoder d)
    (hm : ∀ i : Fin n, ∃ z w : Word d, (∀ j, j ≠ i → z j = w j) ∧ det V.row z w ≠ 0) :
    Genuine (encoded V) := by
  intro S hS hU hp
  have hi : ∃ i : Fin n, ¬ (i.succ ∈ S ↔ (0 : Fin (n+1)) ∈ S) := by
    by_contra! H
    have hc (j : Fin (n+1)) : j ∈ S ↔ (0 : Fin (n+1)) ∈ S := by
      cases j using Fin.cases with
      | zero => rfl
      | succ i => exact H i
    obtain ⟨a,ha⟩ := hS
    exact hU (Finset.eq_univ_of_forall fun j => (hc j).mpr ((hc a).mp ha))
  obtain ⟨i,hi⟩ := hi
  obtain ⟨z,w,hw,hne⟩ := hm i
  exact hne (minor_of_product V hp z w fun j hj => hw j fun e => hi (e ▸ hj))

theorem genuine_of_anchor (V : Encoder d) (hd : ∀ i, 2 ≤ d i) (z : Word d)
    (hm : ∀ w, w ≠ z → det V.row z w ≠ 0) : Genuine (encoded V) := by
  intro S hS hU
  apply genuine_of_minors V _ S hS hU
  intro i
  let a : Fin (d i) := ⟨0,by have := hd i; omega⟩
  let b : Fin (d i) := ⟨1,hd i⟩
  have hab : a ≠ b := by intro h; have := congrArg Fin.val h; simp [a,b] at this
  obtain ⟨c,hc⟩ : ∃ c : Fin (d i), c ≠ z i := by
    by_cases ha : a = z i
    · exact ⟨b, by rw [← ha]; exact hab.symm⟩
    · exact ⟨a,ha⟩
  refine ⟨z,Function.update z i c,fun j hj => (Function.update_of_ne hj _ _).symm,hm _ ?_⟩
  intro h
  exact hc (by simpa using congrFun h i)

end
end SingleCopyGisin.Svetlichny
