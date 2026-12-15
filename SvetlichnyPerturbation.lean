module

public import SvetlichnyMove

@[expose] public section

namespace SingleCopyGisin.Svetlichny
open scoped BigOperators
noncomputable section

variable {X Y A U I L : Type} [Fintype A] [Fintype I] [Fintype U] [Fintype L] [DecidableEq I]
variable {M : X → Ensemble A} {w : U → ℝ} {K ε : ℝ} {H : Table X Y A U}

namespace Routes

variable (D : Routes M I) (P : Partition w I K) (E : Expansion M w H L)

def routeTerm (i : I) (l : L) : Table X Y A U := fun x y a u =>
  D.piece E i l x a * P.withinCell i (E.g l y) u +
  D.piece E i l x a * (P.mass i (E.g l y) * P.betweenCells i (D.via i x) u) +
  D.piece E i l x a * (P.mass i (E.g l y) * P.betweenCells (D.via i x) (D.root x) u)

omit [Fintype I] in
theorem routeTerm_sum (i : I) (h₀ : ∀ x y u, ∑ a, H x y a u = 0)
    (hz : ∀ x y a u, D.bad (P.cell u) x a → H x y a u = 0)
    (x : X) (y : Y) (a : A) (u : U) :
    (∑ l, D.routeTerm P E i l x y a u) =
       P.withinCell i (H x y a) u +
       P.mass i (H x y a) * P.betweenCells i (D.via i x) u +
       P.mass i (H x y a) * P.betweenCells (D.via i x) (D.root x) u := by
  let f := fun l => D.piece E i l x a
  let g := fun l => E.g l y
  have h := D.piece_eq E P.toCells h₀ hz x y a i
  rw [P.within_products _ f g i h,P.mass_products _ f g i h]
  simp only [routeTerm,f,g,Finset.sum_add_distrib,Finset.sum_mul,mul_assoc]

theorem routeTerm_fits (i : I) (l : L) :
    Fits M w (D.excluded P) (D.routeTerm P E i l)
      ((1+2*(Fintype.card I : ℝ)^2)*380*K*E.c l) := by
  let g (j k : I) (y : Y) (u : U) := P.mass i (E.g l y) * P.betweenCells j k u
  have hn := E.nonneg l
  have hf := D.piece_bound E i l
  have hm := D.piece_mean E i l
  have hg (j k : I) (y : Y) (u : U) : |g j k y u| ≤ 2*K*E.c l*w u :=
    P.bound_between i j k (E.g l y) hn (E.right l y) u
  have ht (j k : I) (y : Y) : ∑ u, g j k y u = 0 := by
    simp only [g,← Finset.mul_sum,Cells.between_total,mul_zero]
  have hs (j k : I) (y : Y) (u : U) (hj : P.cell u ≠ j) (hk : P.cell u ≠ k) :
      g j k y u = 0 := by unfold g; rw [P.between_support j k u hj hk,mul_zero]
  have q₀ := D.fits_pair P i i (D.diag i) hn (D.piece E i l)
    (fun y => P.withinCell i (E.g l y)) hf hm
    (fun y => P.bound_within i _ hn (E.right l y)) (fun y => P.within_total i _)
    (fun y u h _ => P.within_support i _ u h) (fun x a h => D.piece_zero E i l x a (Or.elim h id id))
  have q₁ := D.fits_moving P hn (D.piece E i l) g (fun _ => i) (D.via i)
    (D.first i) hf hm hg ht hs (fun x a h => D.piece_zero E i l x a
      (h.resolve_right (D.clear i x a)))
  have q₂ := D.fits_moving P hn (D.piece E i l) g (D.via i) D.root (D.last i)
    hf hm hg ht hs (fun x a h => ((D.clear i x a) (h.resolve_right (D.free x a))).elim)
  refine ((q₀.add q₁).add q₂).mono P.nonnegative ?_
  exact le_of_eq (by ring)

theorem fits (h : small M w H ε) (h₀ : ∀ x y u, ∑ a, H x y a u = 0)
    (h₁ : ∀ x y a, ∑ u, H x y a u = 0)
    (hz : ∀ x y a u, D.bad (P.cell u) x a → H x y a u = 0) :
    Fits M w (D.excluded P) H
      ((Fintype.card I : ℝ)*((1+2*(Fintype.card I : ℝ)^2)*380*K)*ε) := by
  obtain ⟨n,F,hF⟩ := h
  have he : H = ∑ i, ∑ l, D.routeTerm P F i l := by
    funext x y a u
    simp only [Finset.sum_apply]
    refine (P.transfer _ (h₁ x y a) (D.root x) (fun i => D.via i x) u).trans ?_
    exact Finset.sum_congr rfl fun i _ => (D.routeTerm_sum P F i h₀ hz x y a u).symm
  have q := Fits.sum fun i => Fits.sum (fun l => D.routeTerm_fits P F i l)
  rw [he]
  apply q.mono P.nonnegative
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum,← mul_assoc]
  have hk : 0 ≤ K := by linarith [P.large]
  exact mul_le_mul_of_nonneg_left hF (by positivity)

end Routes
end
end SingleCopyGisin.Svetlichny
