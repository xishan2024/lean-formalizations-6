module

public import SvetlichnyLocal

@[expose] public section

namespace SingleCopyGisin.Svetlichny
open scoped BigOperators
noncomputable section

variable {X Y A B L : Type} [Fintype A] [Fintype B] [Fintype L]

abbrev Table (X Y A B : Type) := X → Y → A → B → ℝ

structure Mixture (P : Table X Y A B) where
  count : ℕ
  w : Fin count → ℝ
  nonneg : ∀ l, 0 ≤ w l
  F : Fin count → Response X A
  G : Fin count → Response Y B
  eqn : ∀ x y a b, P x y a b = ∑ l, w l * (F l).prob x a * (G l).prob y b

def InCone (P : Table X Y A B) := Nonempty (Mixture P)

variable {P Q : Table X Y A B}

theorem cone_of_sum (w : L → ℝ) (hw : ∀ l, 0 ≤ w l)
    (F : L → Response X A) (G : L → Response Y B)
    (he : ∀ x y a b, P x y a b = ∑ l, w l * (F l).prob x a * (G l).prob y b) :
    InCone P := by
  let e := (Fintype.equivFin L).symm
  exact ⟨⟨_,w ∘ e,fun k => hw (e k),F ∘ e,G ∘ e,fun x y a b =>
    (he x y a b).trans (e.sum_comp (fun l => w l * (F l).prob x a * (G l).prob y b)).symm⟩⟩

theorem InCone.local_of_total (h : InCone P) (x : X) (y : Y)
    (ht : ∑ a, ∑ b, P x y a b = 1) : Local P := by
  obtain ⟨m⟩ := h
  refine local_of_sum m.w m.nonneg ?_ m.F m.G m.eqn
  simpa only [m.eqn, Finset.sum_comm (s := Finset.univ (α := B))
    (t := Finset.univ (α := Fin m.count)), ← Finset.mul_sum, Response.total, mul_one,
    Finset.sum_comm (s := Finset.univ (α := A)) (t := Finset.univ (α := Fin m.count))]
    using ht

theorem cone_zero : InCone (0 : Table X Y A B) := by
  refine cone_of_sum (L := Fin 0) (fun _ => 0) (fun _ => le_rfl)
    Fin.elim0 Fin.elim0 ?_
  intros; simp

theorem InCone.add (h : InCone P) (k : InCone Q) : InCone (P + Q) := by
  obtain ⟨m⟩ := h
  obtain ⟨n⟩ := k
  refine cone_of_sum (Sum.elim m.w n.w) (by rintro (i|i); exact m.nonneg i; exact n.nonneg i)
    (Sum.elim m.F n.F) (Sum.elim m.G n.G) ?_
  intro x y a b
  simp only [Pi.add_apply,m.eqn,n.eqn,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]

theorem cone_sum {I : Type} (s : Finset I) (p : I → Table X Y A B)
    (h : ∀ i ∈ s, InCone (p i)) : InCone (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (cone_zero (X := X) (Y := Y) (A := A) (B := B))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem cone_product (f : X → A → ℝ) (g : Y → B → ℝ)
    (hf : ∀ x a, 0 ≤ f x a) (ht : ∀ x, ∑ a, f x a = 1)
    (hg : ∀ y b, 0 ≤ g y b) {c : ℝ} (hc : 0 ≤ c) (hu : ∀ y, ∑ b, g y b = c) :
    InCone (fun x y a b => f x a * g y b) := by
  rcases hc.eq_or_lt with h|h
  · have hz (y : Y) (b : B) : g y b = 0 :=
      le_antisymm ((Finset.single_le_sum (fun i _ => hg y i) (Finset.mem_univ b)).trans
        ((hu y).trans h.symm).le) (hg y b)
    simp_rw [hz,mul_zero]
    exact cone_zero
  let G : Response Y B := ⟨fun y b => g y b / c,fun y b => div_nonneg (hg y b) hc,
    fun y => by rw [← Finset.sum_div,hu,div_self h.ne']⟩
  refine cone_of_sum (L := Unit) (fun _ => c) (fun _ => hc) (fun _ => ⟨f,hf,ht⟩)
    (fun _ => G) ?_
  intro x y a b
  simp only [Fintype.sum_unique,G]
  field_simp

theorem cone_shared (p : X → A → B → ℝ) (w : B → ℝ)
    (hw : ∀ b, 0 ≤ w b) (hp : ∀ x a b, 0 ≤ p x a b)
    (ht : ∀ x b, ∑ a, p x a b = w b) :
    InCone (fun x (_ : Y) a b => p x a b) := by
  classical
  let q : B → Table X Y A B := fun i x _ a b => if b = i then p x a i else 0
  have he : (fun x (_ : Y) a b => p x a b) = ∑ i, q i := by
    funext x y a b
    simp [q,Finset.sum_apply]
  rw [he]
  apply cone_sum
  intro i _
  rcases (hw i).eq_or_lt with h|h
  · have hz (x : X) (a : A) : p x a i = 0 :=
      le_antisymm ((Finset.single_le_sum (fun j _ => hp x j i) (Finset.mem_univ a)).trans
        ((ht x i).trans h.symm).le) (hp x a i)
    have : q i = 0 := by funext x y a b; simp [q,hz]
    rw [this]; exact cone_zero
  let f := fun x a => p x a i / w i
  let g := fun (_ : Y) (b : B) => if b = i then w i else 0
  have he' : q i = fun x y a b => f x a * g y b := by
    funext x y a b
    by_cases hb : b = i <;> simp [q,f,g,hb,h.ne']
  rw [he']
  exact cone_product f g (fun x a => div_nonneg (hp x a i) (hw i))
    (fun x => by simp only [f,← Finset.sum_div,ht,div_self h.ne'])
    (fun y b => by unfold g; split <;> [exact hw i; exact le_rfl]) (hw i) (fun y => by simp [g])

end
end SingleCopyGisin.Svetlichny
