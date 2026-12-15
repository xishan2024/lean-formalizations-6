module

public import SvetlichnyCost

@[expose] public section

namespace SingleCopyGisin.Svetlichny

open scoped BigOperators
noncomputable section

variable {X Y A I U L : Type} [Fintype A] [Fintype I] [Fintype U] [Fintype L] [DecidableEq I]

structure Routes (M : X → Ensemble A) (I : Type) where
  bad : I → X → A → Prop
  link : I → I → Prop
  diag : ∀ i, link i i
  R : I → I → Response X A
  bound : ∀ i j x a, (R i j).prob x a ≤ 9*(M x).p a
  zero : ∀ i j, link i j → ∀ x a, bad i x a ∨ bad j x a → (R i j).prob x a = 0
  root : X → I
  via : I → X → I
  free : ∀ x a, ¬bad (root x) x a
  clear : ∀ i x a, ¬bad (via i x) x a
  first : ∀ i x, link i (via i x)
  last : ∀ i x, link (via i x) (root x)

structure Partition (w : U → ℝ) (I : Type) (K : ℝ) extends Cells U I where
  nonnegative : ∀ u, 0 ≤ w u
  sum : ∑ u, w u = 1
  norm : ∀ i u, e i u ≤ K * w u
  large : 1 ≤ K

variable {M : X → Ensemble A} {w : U → ℝ} {K : ℝ} {H : Table X Y A U}

namespace Partition

omit [Fintype I] in
theorem bound_within (P : Partition w I K) (i : I) (g : U → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (hg : ∀ u, |g u| ≤ c*w u) (u : U) :
    |P.withinCell i g u| ≤ 2*K*c*w u := by
  have hm := P.mass_bound i g P.sum P.nonnegative hc hg
  have he := mul_le_mul (P.norm i u) hm (abs_nonneg _) (by
    linarith [P.nonneg i u,P.norm i u])
  have ht : |if P.cell u = i then g u else 0| ≤ c*w u := by
    split <;> [exact hg u;simpa using mul_nonneg hc (P.nonnegative u)]
  unfold Cells.withinCell
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (P.nonneg i u)]
  linarith [mul_le_mul_of_nonneg_right P.large (mul_nonneg hc (P.nonnegative u))]

omit [Fintype I] in
theorem bound_between (P : Partition w I K) (i j k : I) (g : U → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (hg : ∀ u, |g u| ≤ c*w u) (u : U) :
    |P.mass i g * P.betweenCells j k u| ≤ 2*K*c*w u := by
  have hm := P.mass_bound i g P.sum P.nonnegative hc hg
  have he : |P.betweenCells j k u| ≤ 2*K*w u := by
    unfold Cells.betweenCells
    rw [abs_le]
    constructor <;> linarith [P.nonneg j u,P.nonneg k u,P.norm j u,P.norm k u]
  rw [abs_mul]
  refine (mul_le_mul hm he (abs_nonneg _) hc).trans_eq ?_
  ring

end Partition

namespace Routes

variable (D : Routes M I) (E : Expansion M w H L)

def piece (i : I) (l : L) (x : X) (a : A) :=
  centered (D.bad i x) ((D.R i i).prob x) (E.f l x) a

omit [Fintype I] [DecidableEq I] [Fintype U] in
theorem piece_mean (i : I) (l : L) (x : X) :
    ∑ a, D.piece E i l x a = 0 :=
  centered_mean _ _ _ ((D.R i i).total x)

omit [Fintype I] [DecidableEq I] [Fintype U] in
theorem piece_zero (i : I) (l : L) (x : X) (a : A) (ha : D.bad i x a) :
    D.piece E i l x a = 0 :=
  centered_zero _ _ _ _ ha (D.zero i i (D.diag i) x a (.inl ha))

omit [Fintype I] [DecidableEq I] [Fintype U] in
theorem piece_bound (i : I) (l : L) (x : X) (a : A) :
    |D.piece E i l x a| ≤ 10*(M x).p a :=
  centered_bound (M x) _ _ _ (fun b => by
    rw [abs_of_nonneg ((D.R i i).nonneg x b)]; exact D.bound _ _ _ _) (E.left l x) a

omit [Fintype I] [DecidableEq I] in
theorem piece_eq (C : Cells U I) (h₀ : ∀ x y u, ∑ a, H x y a u = 0)
    (hz : ∀ x y a u, D.bad (C.cell u) x a → H x y a u = 0)
    (x : X) (y : Y) (a : A) (i : I) (u : U) (hu : C.cell u = i) :
    H x y a u = ∑ l, D.piece E i l x a * E.g l y u := by
  subst i
  exact centered_products (D.bad (C.cell u) x) _ (fun b => H x y b u)
    (fun l => E.f l x) (fun l => E.g l y u) (fun b => E.eqn x y b u)
    (fun b => hz x y b u) (h₀ x y u) a

end Routes
end
end SingleCopyGisin.Svetlichny
