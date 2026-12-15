module

public import SingleCopyGisin

@[expose] public section

namespace SingleCopyGisin.Svetlichny

open scoped BigOperators
noncomputable section

variable {X Y A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]

structure Response (X A : Type) [Fintype A] where
  prob : X → A → ℝ
  nonneg : ∀ x a, 0 ≤ prob x a
  total : ∀ x, ∑ a, prob x a = 1

structure Model (P : X → Y → A → B → ℝ) where
  count : ℕ
  weight : Fin count → ℝ
  nonneg : ∀ k, 0 ≤ weight k
  total : ∑ k, weight k = 1
  left : Fin count → Response X A
  right : Fin count → Response Y B
  decomposes : ∀ x y a b, P x y a b =
    ∑ k, weight k * (left k).prob x a * (right k).prob y b

def Local (P : X → Y → A → B → ℝ) : Prop := Nonempty (Model P)

variable {P : X → Y → A → B → ℝ}

theorem local_of_sum {L : Type} [Fintype L] (w : L → ℝ)
    (hw : ∀ l, 0 ≤ w l) (ht : ∑ l, w l = 1)
    (F : L → Response X A) (G : L → Response Y B)
    (he : ∀ x y a b, P x y a b = ∑ l, w l * (F l).prob x a * (G l).prob y b) :
    Local P := by
  let e := (Fintype.equivFin L).symm
  exact ⟨⟨_,w ∘ e,fun k => hw (e k),(e.sum_comp w).trans ht,F ∘ e,G ∘ e,
    fun x y a b => (he x y a b).trans
      (e.sum_comp (fun l => w l * (F l).prob x a * (G l).prob y b)).symm⟩⟩

def Response.map [DecidableEq C] (F : Response X A) (f : X → A → C) :
    Response X C where
  prob x c := ∑ a, if f x a = c then F.prob x a else 0
  nonneg x c := Finset.sum_nonneg fun a _ => by split <;> [exact F.nonneg x a; exact le_rfl]
  total x := by rw [Finset.sum_comm]; simp [F.total]

def coarsen [DecidableEq C] [DecidableEq D] (P : X → Y → A → B → ℝ)
    (f : X → A → C) (g : Y → B → D) (x : X) (y : Y) (c : C) (d : D) : ℝ :=
  ∑ a, ∑ b, if f x a = c ∧ g y b = d then P x y a b else 0

theorem Local.coarsen [DecidableEq C] [DecidableEq D] (h : Local P)
    (f : X → A → C) (g : Y → B → D) : Local (coarsen P f g) := by
  obtain ⟨M⟩ := h
  refine local_of_sum M.weight M.nonneg M.total
    (fun k => (M.left k).map f) (fun k => (M.right k).map g) ?_
  intro x y c d
  unfold Svetlichny.coarsen
  simp only [M.decomposes, Response.map, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  rw [Finset.sum_comm (s := Finset.univ (α := Fin M.count))]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm (s := Finset.univ (α := Fin M.count))]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : f x a = c <;> by_cases hb : g y b = d <;> simp [ha,hb]

theorem Local.sum_right (h : Local P) (x : X) (y y' : Y) (a : A) :
    ∑ b, P x y a b = ∑ b, P x y' a b := by
  obtain ⟨M⟩ := h
  simp only [M.decomposes]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := B))]
  simp only [← Finset.mul_sum, Response.total]

theorem Local.sum_left (h : Local P) (x x' : X) (y : Y) (b : B) :
    ∑ a, P x y a b = ∑ a, P x' y a b := by
  obtain ⟨M⟩ := h
  simp only [M.decomposes]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := A))]
  simp only [← Finset.sum_mul, ← Finset.mul_sum, Response.total]

end
end SingleCopyGisin.Svetlichny
