module

public import SvetlichnyGrid
public import SvetlichnyTransfer

@[expose] public section

namespace SingleCopyGisin.Svetlichny
open scoped BigOperators
noncomputable section

variable {X Y A U L I : Type} [Fintype A] [Fintype U] [Fintype L] [Fintype I]
variable {M : X → Ensemble A} {w : U → ℝ}

structure Expansion (M : X → Ensemble A) (w : U → ℝ) (H : Table X Y A U)
    (L : Type) [Fintype L] where
  f : L → X → A → ℝ
  g : L → Y → U → ℝ
  c : L → ℝ
  nonneg : ∀ l, 0 ≤ c l
  left : ∀ l x a, |f l x a| ≤ (M x).p a
  right : ∀ l y u, |g l y u| ≤ c l * w u
  eqn : ∀ x y a u, H x y a u = ∑ l, f l x a * g l y u

def small (M : X → Ensemble A) (w : U → ℝ) (H : Table X Y A U) (ε : ℝ) :=
  ∃ (n : ℕ) (E : Expansion M w H (Fin n)), ∑ i, E.c i ≤ ε

variable {H J : Table X Y A U} {ε δ : ℝ}

omit [Fintype U] in
theorem Expansion.small_of_le (E : Expansion M w H L) (h : ∑ i, E.c i ≤ ε) :
    small M w H ε := by
  let e := (Fintype.equivFin L).symm
  refine ⟨_,⟨E.f ∘ e,E.g ∘ e,E.c ∘ e,fun i => E.nonneg (e i),
    fun i => E.left (e i),fun i => E.right (e i),?_⟩,(e.sum_comp E.c).trans_le h⟩
  intro x y a u
  exact (E.eqn x y a u).trans (e.sum_comp (fun i => E.f i x a * E.g i y u)).symm

omit [Fintype U] in
theorem small.sub (h : small M w H ε) (k : small M w J δ) : small M w (H-J) (ε+δ) := by
  obtain ⟨n,E,he⟩ := h
  obtain ⟨m,F,hf⟩ := k
  let G : Expansion M w (H-J) (Fin n ⊕ Fin m) :=
    ⟨Sum.elim E.f F.f,Sum.elim E.g (fun j y u => -F.g j y u),Sum.elim E.c F.c,
      by rintro (i|j); exact E.nonneg i; exact F.nonneg j,
      by rintro (i|j); exact E.left i; exact F.left j,
      by
        rintro (i|j) y u
        · exact E.right i y u
        · simpa using F.right j y u,
      by
        intro x y a u
        simp [Fintype.sum_sum_type,E.eqn,F.eqn,Finset.sum_neg_distrib,sub_eq_add_neg]⟩
  apply G.small_of_le
  simpa only [G,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr] using
    (show (∑ i, E.c i) + ∑ i, F.c i ≤ ε+δ from add_le_add he hf)

omit [Fintype U] in
theorem small.sum {D : I → Table X Y A U} {c : I → ℝ}
    (h : ∀ i, small M w (D i) (c i)) : small M w (∑ i, D i) (∑ i, c i) := by
  classical
  unfold small at h
  choose n E he using h
  let G : Expansion M w (∑ i, D i) (Σ i, Fin (n i)) :=
    ⟨fun i => (E i.1).f i.2,fun i => (E i.1).g i.2,fun i => (E i.1).c i.2,
      fun i => (E i.1).nonneg i.2,fun i => (E i.1).left i.2,fun i => (E i.1).right i.2,
      by
        intro x y a u
        simp only [Finset.sum_apply,Fintype.sum_sigma]
        exact Finset.sum_congr rfl fun i _ => (E i).eqn x y a u⟩
  apply G.small_of_le
  rw [Fintype.sum_sigma]
  exact Finset.sum_le_sum fun i _ => he i

theorem unit_coord (v : Vec) (hv : dot v v = 1) (i : Fin 3) : |v i| ≤ 1 := by
  have h := Finset.single_le_sum (s := Finset.univ) (f := fun j => v j * v j)
    (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
  unfold dot at hv
  nlinarith [sq_abs (v i)]

omit [Fintype U] in
theorem small_kernel (M : X → Ensemble A) (hw : ∀ u, 0 ≤ w u) (z : U → Vec)
    (v : Y → U → Vec) (hδ : 0 ≤ δ) (hv : ∀ y u i, |v y u i - z u i| ≤ δ) :
    small M w (fun x y a u => density M w (v y) x a u - density M w z x a u) (3*δ) := by
  let E : Expansion M w (fun x y a u =>
      density M w (v y) x a u - density M w z x a u) (Fin 3) :=
    ⟨fun i x a => (M x).p a * (M x).t a i,fun i y u => w u * (v y u i - z u i),
      fun _ => δ,fun _ => hδ,
      fun i x a => by
        rw [abs_mul,abs_of_nonneg ((M x).nonneg a)]
        exact mul_le_of_le_one_right ((M x).nonneg a) (unit_coord _ ((M x).unit a) i),
      fun i y u => by
        rw [abs_mul,abs_of_nonneg (hw u),mul_comm δ]
        exact mul_le_mul_of_nonneg_left (hv y u i) (hw u),
      by
        intro x y a u
        simp only [density,kernel,dot,Fin.sum_univ_three]
        ring⟩
  apply E.small_of_le
  simp [E]

def changeTable (E : Layer X Y A U) : Table X Y A U :=
  fun x y a u => E.value x y a u - E.base x a u

theorem small_layer (M : X → Ensemble A) (E : Layer X Y A U)
    (ht : ∑ u, w u = 1) {K : ℝ} (hk : 0 ≤ K)
    (hh : ∀ u, E.P.h u ≤ K*w u)
    (hf : ∀ x a, E.F x a ≤ (M x).p a)
    (hr : ∀ x a, E.R.prob x a ≤ 9*(M x).p a)
    (hδ : 0 ≤ δ) (hg : ∀ y u, |E.g y u - E.g₀ u| ≤ δ*w u) :
    small M w (changeTable E) (10*δ*(1+K)) := by
  have hsum (y : Y) : |∑ u, (E.g y u - E.g₀ u)| ≤ δ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun u _ => hg y u).trans_eq ?_)
    rw [← Finset.mul_sum,ht,mul_one]
  let D : Expansion M w (changeTable E) Unit :=
    ⟨fun _ x a => (E.F x a - (∑ i, E.F x i) * E.R.prob x a)/10,
      fun _ y u => 10*(E.g y u - E.g₀ u - (∑ v, (E.g y v - E.g₀ v))*E.P.h u),
      fun _ => 10*δ*(1+K),fun _ => by positivity,
      fun _ x a => by
        have hp := mul_nonneg (Finset.sum_nonneg (s := Finset.univ) fun i _ => E.nonneg x i)
          (E.R.nonneg x a)
        have hu := mul_le_of_le_one_left (E.R.nonneg x a) (E.mean x)
        rw [abs_le]
        constructor <;> linarith [(M x).nonneg a,E.nonneg x a,hf x a,hr x a],
      fun _ y u => by
        rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 10)]
        have hg' := abs_sub (E.g y u - E.g₀ u) ((∑ v, (E.g y v - E.g₀ v))*E.P.h u)
        rw [abs_mul,abs_of_nonneg (E.P.h_nonneg u)] at hg'
        have hb := mul_le_mul (hsum y) (hh u) (E.P.h_nonneg u) hδ
        linarith [hg y u],
      by
        intro x y a u
        simp only [changeTable,Layer.value_sub_base,Fintype.sum_unique]
        ring⟩
  exact D.small_of_le (by simp [D])

theorem small_grid {r K : ℝ} (S : Sector M Y U r) (G : S.Grid)
    (hw : ∀ u, S.w u ≤ w u) (ht : ∑ u, w u = 1)
    (hk : 0 ≤ K) (hh : ∀ u, S.h u ≤ K*w u) (hδ : 0 ≤ δ)
    (hg : ∀ y u, |S.t y u - S.t₀ u| ≤ δ) :
    small M w (∑ b : G.levels, changeTable (G.term b)) (40*r*δ*(1+K)) := by
  have h (b : G.levels) : small M w (changeTable (G.term b))
      (10*((b.val-G.lo b)*δ)*(1+K)) := by
    have hb := G.bounds b b.property
    have hD := mul_nonneg (sub_nonneg.mpr hb.1) hδ
    exact small_layer M (G.term b) ht hk hh (S.left_le b) S.shared_bound hD
      (fun y u => (S.g_change _ _ hb.1 hb.2 y u (hg y u)).trans
        (mul_le_mul_of_nonneg_left (hw u) hD))
  have H := small.sum h
  rw [← Finset.sum_mul,← Finset.mul_sum,← Finset.sum_mul,G.total_length] at H
  convert H using 1
  ring

theorem centered_bound (M : Ensemble A) (bad : A → Prop) (R f : A → ℝ)
    (hr : ∀ a, |R a| ≤ 9*M.p a) (hf : ∀ a, |f a| ≤ M.p a) (a : A) :
    |centered bad R f a| ≤ 10*M.p a := by
  have hm (b : A) : |mask bad f b| ≤ M.p b := by
    unfold mask
    split <;> [simpa using M.nonneg b; exact hf b]
  have ht : |∑ b, mask bad f b| ≤ 1 :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hm i).trans_eq M.total)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  linarith [mul_le_of_le_one_left (abs_nonneg (R a)) ht,hr a,hm a]

omit [Fintype I] in
theorem Cells.mass_bound [DecidableEq I] (C : Cells U I) (i : I) (g : U → ℝ)
    (ht : ∑ u, w u = 1) (hw : ∀ u, 0 ≤ w u) {c : ℝ} (hc : 0 ≤ c)
    (hg : ∀ u, |g u| ≤ c*w u) : |C.mass i g| ≤ c := by
  have he (u : U) : |if C.cell u = i then g u else 0| ≤ c*w u := by
    split <;> [exact hg u; simpa using mul_nonneg hc (hw u)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun u _ => he u).trans_eq ?_)
  rw [← Finset.mul_sum,ht,mul_one]

end
end SingleCopyGisin.Svetlichny
