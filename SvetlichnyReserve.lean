module

public import SvetlichnyRouting

@[expose] public section

namespace SingleCopyGisin.Svetlichny
open scoped BigOperators
noncomputable section

variable {X Y A U I L : Type} [Fintype A] [Fintype U] [Fintype L]
variable {M : X → Ensemble A} {w : U → ℝ} {K : ℝ} {H : Table X Y A U}

def Fits (M : X → Ensemble A) (w : U → ℝ) (bad : X → A → U → Prop)
    (H : Table X Y A U) (c : ℝ) : Prop :=
  ∃ (n : ℕ) (E : Fin n → Correction X Y A U),
    (∀ x y a u, H x y a u = ∑ i, (E i).f x a * (E i).g y u) ∧
    (∀ x a u, (∑ i, (E i).reserve x a u) ≤ c*(M x).p a*w u) ∧
    (∀ x a u, bad x a u → (∑ i, (E i).reserve x a u) = 0)

variable {bad : X → A → U → Prop} {c : ℝ}

theorem fits_of_family (E : L → Correction X Y A U)
    (he : ∀ x y a u, H x y a u = ∑ i, (E i).f x a * (E i).g y u)
    (hb : ∀ x a u, (∑ i, (E i).reserve x a u) ≤ c*(M x).p a*w u)
    (hz : ∀ x a u, bad x a u → (∑ i, (E i).reserve x a u) = 0) :
    Fits M w bad H c := by
  let e := (Fintype.equivFin L).symm
  refine ⟨_,E ∘ e,?_,?_,?_⟩
  · intro x y a u
    exact (he x y a u).trans (e.sum_comp (fun i => (E i).f x a * (E i).g y u)).symm
  · intro x a u
    exact (e.sum_comp fun i => (E i).reserve x a u).trans_le (hb x a u)
  · intro x a u h
    exact (e.sum_comp fun i => (E i).reserve x a u).trans (hz x a u h)

theorem Fits.sum {D : L → Table X Y A U} {r : L → ℝ}
    (h : ∀ i, Fits M w bad (D i) (r i)) :
    Fits M w bad (∑ i, D i) (∑ i, r i) := by
  classical
  unfold Fits at h
  choose n E he hb hz using h
  refine fits_of_family (fun i : Σ l, Fin (n l) => E i.1 i.2) ?_ ?_ ?_
  · intro x y a u
    simp only [Finset.sum_apply,Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun i _ => he i x y a u
  · intro x a u
    rw [Fintype.sum_sigma,Finset.sum_mul,Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => hb i x a u
  · intro x a u hu
    rw [Fintype.sum_sigma]
    exact Finset.sum_eq_zero fun i _ => hz i x a u hu

theorem Fits.add {D : Table X Y A U} {r : ℝ}
    (h : Fits M w bad H c) (k : Fits M w bad D r) :
    Fits M w bad (H+D) (c+r) := by
  obtain ⟨n,E,he,hb,hz⟩ := h
  obtain ⟨m,F,fe,fb,fz⟩ := k
  refine fits_of_family (Sum.elim E F) ?_ ?_ ?_
  · intro x y a u
    simp only [Pi.add_apply,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,he,fe]
  · intro x a u
    simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,add_mul]
    exact add_le_add (hb x a u) (fb x a u)
  · intro x a u h
    simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,hz x a u h,fz x a u h,zero_add]

theorem Fits.mono {r : ℝ} (h : Fits M w bad H c) (hw : ∀ u, 0 ≤ w u) (hc : c ≤ r) :
    Fits M w bad H r := by
  obtain ⟨n,E,he,hb,hz⟩ := h
  exact ⟨n,E,he,fun x a u => (hb x a u).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc ((M x).nonneg a)) (hw u)),hz⟩

theorem reserve_zero (E : Correction X Y A U) (x : X) (a : A) (u : U)
    (h : E.D u = 0 ∨ (E.f x a = 0 ∧ E.R.prob x a = 0)) : E.reserve x a u = 0 := by
  rcases h with h|⟨h,k⟩
  · simp [Correction.reserve,h]
  · simp [Correction.reserve,fill,Correction.pos,Correction.neg,h,k]

theorem fits_product (M : X → Ensemble A) (R : Response X A)
    (f : X → A → ℝ) (g : Y → U → ℝ) (d : U → ℝ)
    (hf : ∀ x a, |f x a| ≤ 10*(M x).p a) (hm : ∀ x, ∑ a, f x a = 0)
    (hr : ∀ x a, R.prob x a ≤ 9*(M x).p a)
    (hg : ∀ y u, |g y u| ≤ d u) (ht : ∀ y, ∑ u, g y u = 0)
    (hn : ∀ u, 0 ≤ d u) (hd : ∀ u, d u ≤ c*w u)
    (hz : ∀ x a u, bad x a u → d u = 0 ∨ (f x a = 0 ∧ R.prob x a = 0)) :
    Fits M w bad (fun x y a u => f x a * g y u) (190*c) := by
  have hb (x : X) (a : A) : |f x a / 10| ≤ (M x).p a := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<10)]
    linarith [hf x a]
  let E : Correction X Y A U := {
    f := fun x a => f x a / 10
    g := fun y u => 10*g y u
    R := R
    D := fun u => 10*d u
    mean := fun x => by rw [← Finset.sum_div,hm,zero_div]
    norm := fun x => (Finset.sum_le_sum fun a _ =>
      max_le ((le_abs_self _).trans (hb x a)) ((M x).nonneg a)).trans_eq (M x).total
    integral := fun y => by rw [← Finset.mul_sum,ht,mul_zero]
    bound := fun y u => by
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 10)]
      linarith [hg y u]
    nonneg := fun u => by linarith [hn u] }
  refine fits_of_family (fun _ : Unit => E) ?_ ?_ ?_
  · intro x y a u
    simp only [Fintype.sum_unique,E]
    ring
  · intro x a u
    rw [Fintype.sum_unique]
    refine (E.reserve_bound x a u).trans ?_
    have e : |E.f x a| + 2*E.R.prob x a ≤ 19*(M x).p a := by
      simp only [E]
      linarith [hb x a,hr x a]
    refine (mul_le_mul_of_nonneg_right e (E.nonneg u)).trans ?_
    simp only [E]
    linarith [mul_le_mul_of_nonneg_left (hd u) ((M x).nonneg a)]
  · intro x a u hu
    rw [Fintype.sum_unique]
    apply reserve_zero
    rcases hz x a u hu with h|⟨h,k⟩
    · left; simp [E,h]
    · right; simp [E,h,k]

end
end SingleCopyGisin.Svetlichny
