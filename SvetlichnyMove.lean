module

public import SvetlichnyReserve

@[expose] public section

namespace SingleCopyGisin.Svetlichny

open scoped BigOperators
noncomputable section

variable {X Y A U I L : Type} [Fintype A] [Fintype I] [Fintype U] [Fintype L] [DecidableEq I]
variable {M : X → Ensemble A} {w : U → ℝ} {K : ℝ} {H : Table X Y A U}

namespace Routes

variable (D : Routes M I) (P : Partition w I K)

omit [Fintype I] [DecidableEq I] in
def excluded (x : X) (a : A) (u : U) : Prop := D.bad (P.cell u) x a

omit [Fintype I] in
theorem fits_pair (i j : I) (hij : D.link i j) {c : ℝ} (hc : 0 ≤ c)
    (f : X → A → ℝ) (g : Y → U → ℝ)
    (hf : ∀ x a, |f x a| ≤ 10*(M x).p a) (hm : ∀ x, ∑ a, f x a = 0)
    (hg : ∀ y u, |g y u| ≤ 2*K*c*w u) (ht : ∀ y, ∑ u, g y u = 0)
    (hs : ∀ y u, P.cell u ≠ i → P.cell u ≠ j → g y u = 0)
    (hz : ∀ x a, D.bad i x a ∨ D.bad j x a → f x a = 0) :
    Fits M w (D.excluded P) (fun x y a u => f x a * g y u) (190*(2*K*c)) := by
  let d := fun u => if P.cell u = i ∨ P.cell u = j then 2*K*c*w u else 0
  have hn (u : U) : 0 ≤ 2*K*c*w u :=
    mul_nonneg (mul_nonneg (by linarith [P.large]) hc) (P.nonnegative u)
  refine fits_product M (D.R i j) f g d hf hm (D.bound i j) ?_ ht ?_ ?_ ?_
  · intro y u
    unfold d
    split
    · exact hg y u
    · rename_i he
      simp [hs y u (fun h => he (.inl h)) (fun h => he (.inr h))]
  · intro u; unfold d; split <;> [exact hn u;exact le_rfl]
  · intro u; unfold d; split <;> [exact le_rfl;exact hn u]
  · intro x a u hu
    unfold excluded at hu
    unfold d
    split
    · rename_i he
      have e : D.bad i x a ∨ D.bad j x a :=
        he.elim (fun h => .inl (h ▸ hu)) (fun h => .inr (h ▸ hu))
      exact .inr ⟨hz x a e,D.zero i j hij x a e⟩
    · exact .inl rfl

theorem fits_moving {c : ℝ} (hc : 0 ≤ c)
    (f : X → A → ℝ) (g : I → I → Y → U → ℝ) (l r : X → I)
    (hl : ∀ x, D.link (l x) (r x))
    (hf : ∀ x a, |f x a| ≤ 10*(M x).p a) (hm : ∀ x, ∑ a, f x a = 0)
    (hg : ∀ i j y u, |g i j y u| ≤ 2*K*c*w u) (ht : ∀ i j y, ∑ u, g i j y u = 0)
    (hs : ∀ i j y u, P.cell u ≠ i → P.cell u ≠ j → g i j y u = 0)
    (hz : ∀ x a, D.bad (l x) x a ∨ D.bad (r x) x a → f x a = 0) :
    Fits M w (D.excluded P) (fun x y a u => f x a * g (l x) (r x) y u)
      ((Fintype.card I : ℝ)^2 * (190*(2*K*c))) := by
  classical
  let e : X → I × I := fun x => (l x,r x)
  let T := Set.range e
  let _ : Fintype T := Fintype.ofFinite _
  let p : T → X → A → ℝ := fun k x a => if e x = k.val then f x a else 0
  let W : T → Table X Y A U := fun k x y a u => p k x a * g k.val.1 k.val.2 y u
  have hW (k : T) : Fits M w (D.excluded P) (W k) (190*(2*K*c)) := by
    have h : D.link k.val.1 k.val.2 := by
      obtain ⟨b,hb⟩ := k.property
      rw [← hb]
      exact hl b
    refine D.fits_pair P _ _ h hc (p k) _ ?_ ?_ (hg _ _) (ht _ _) (hs _ _) ?_
    · intro x a
      unfold p
      split
      · exact hf _ _
      · rw [abs_zero]; linarith [(M x).nonneg a]
    · intro x
      by_cases he : e x = k.val <;> simp [p,he,hm]
    · intro x a ha
      unfold p
      split
      · rename_i he
        exact hz x a (by rwa [← he] at ha)
      · rfl
  have he : (fun x y a u => f x a * g (l x) (r x) y u) = ∑ k, W k := by
    funext x y a u
    simp only [Finset.sum_apply]
    let k : T := ⟨e x,x,rfl⟩
    rw [Finset.sum_eq_single k]
    · simp [W,p,k,e]
    · intro k' _ hn
      have hne : e x ≠ k'.val := fun h => hn (Subtype.ext h.symm)
      simp [W,p,hne]
    · simp
  rw [he]
  apply (Fits.sum hW).mono P.nonnegative
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hcard : Fintype.card T ≤ Fintype.card I * Fintype.card I := by
    rw [← Fintype.card_prod]
    exact Fintype.card_le_of_injective (fun k : T => k.val) Subtype.val_injective
  apply mul_le_mul_of_nonneg_right
  · rw [sq]; exact_mod_cast hcard
  · have := P.large; have : 0 ≤ K := by linarith
    positivity

end Routes
end
end SingleCopyGisin.Svetlichny
