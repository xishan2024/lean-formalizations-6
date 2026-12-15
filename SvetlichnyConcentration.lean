module

public import SvetlichnySelection

@[expose] public section

namespace SingleCopyGisin.Svetlichny
open scoped BigOperators
open Distribution
noncomputable section

namespace Distribution

theorem coordinate {I : Type} [Fintype I] [DecidableEq I] {B : I → Type}
    [∀ i, Fintype (B i)] (P : ∀ i, Distribution (B i)) (i : I) (E : B i → Prop) :
    (independent P).prob (fun s => E (s i)) = (P i).prob E := by
  classical
  let f := fun j (b : B j) => if h : j = i then (if E (h ▸ b) then (1:ℝ) else 0) else 1
  have he (s : Config B) : (∏ j, f j (s j)) = if E (s i) then 1 else 0 := by
    rw [Finset.prod_eq_single i]
    · simp [f]
    · intro j _ h
      simp [f,h]
    · simp
  unfold prob mean
  simp only [← he,independent,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j b => (P j).p b * f j b),Finset.prod_eq_single i]
  · simp [f]
  · intro j _ h
    simp [f,h,(P j).total]
  · simp

end Distribution

variable {d n k : ℕ} [NeZero d] [NeZero n] {R : Type} [Fintype R] {S : R → Vec → Prop}
variable {w : R → ℝ} {L ε α β δ η : ℝ}

def CovarianceTail (d n : ℕ) [NeZero d] (β : ℝ) : Prop :=
  ∀ (A : Type) [Fintype A] (M : Frame (Fin d) A),
    (M.sampling.sample n).prob (fun s =>
      ¬ ∀ u : Fin d → ℂ, (∑ j, ‖∑ a, (ray (M.row (s j))).val a * u a‖^2) ≤
        (((2:ℕ) : ℝ)*(n : ℝ)/d) * energy u) ≤ β

omit [NeZero n] in
theorem CovarianceTail.triple_bound (h : CovarianceTail d n β)
    {B : Fin 3 → Type} [∀ i, Fintype (B i)] (M : ∀ i, Frame (Fin d) (B i)) :
    (samples (fun i => (M i).sampling) n).prob
      (fun s => ¬ BoundedSample (sampledRays M s)) ≤ 3*β := by
  classical
  let P := fun i => (M i).sampling.sample n
  let E := fun i (s : Fin n → B i) =>
    ¬ ∀ u : Fin d → ℂ, (∑ j, ‖∑ a, (ray ((M i).row (s j))).val a * u a‖^2) ≤
      (2*(n : ℝ)/d) * energy u
  have he : (fun s : ∀ i, Fin n → B i => ¬ BoundedSample (sampledRays M s)) =
      fun s => ∃ i, E i (s i) := by
    funext s
    exact propext not_forall
  rw [he]
  refine ((independent P).union_bound (fun i s => E i (s i))).trans ?_
  have hi (i) : (independent P).prob (fun s => E i (s i)) ≤ β :=
    (coordinate P i (E i)).trans_le (h _ (M i))
  exact (Finset.sum_le_sum (fun i _ => hi i)).trans_eq (by simp)

namespace Tests
variable (F : Tests S)

theorem accurate_of_empirical (ht : CovarianceTail d n β)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (hδ : 0 ≤ δ) (hε : δ + 3*β*(d : ℝ)^3 < ε)
    (V : Encoder (triple d))
    (hv : ∀ s : TripleSample d n, BoundedSample s →
      ∀ i, |empiricalScore V (F.f i) s - w i| ≤ δ) : F.Accurate w V ε := by
  classical
  intro B _ M i
  let P := samples (fun i => (M i).sampling) n
  let E := fun s => ¬ BoundedSample (sampledRays (n := n) M s)
  let g := fun s => empiricalScore V (F.f i) (sampledRays (n := n) M s)
  have hd : (1 : ℝ) ≤ (d : ℝ)^3 := one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d))
  have hb (s) : |g s - w i| ≤ (d : ℝ)^3 := by
    obtain ⟨h₁,h₂⟩ := F.empirical_range V i (sampledRays M s)
    unfold g
    rw [abs_le]
    constructor <;> linarith [(hw i).1,(hw i).2]
  have hh := P.deviation E g (w i) δ ((d : ℝ)^3) hδ hb
    (fun s hs => hv _ (not_not.mp hs) i)
  have hp : P.prob E ≤ 3*β := ht.triple_bound M
  rw [← F.empirical_eq (n := n)]
  exact lt_of_le_of_lt (hh.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hp (by positivity)))) hε

theorem concentration (hr : F.Regular L) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (ht : CovarianceTail d n β) (hk : 0 < k) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hle : meshError d k L ≤ η^2) {A : Type} [Fintype A] (P : Distribution A)
    (V : A → Encoder (triple d)) (ha : 0 ≤ α)
    (hV : ∀ (s : TripleSample d n), BoundedSample s → ∀ i : R,
      P.prob (fun a => δ < |empiricalScore (V a) (F.f i) s - w i|) ≤ α)
    (hc : (Fintype.card R : ℝ)*(2*k+1:ℝ)^(6*d*n)*α < 1)
    (hε : δ + η + 3*β*(d : ℝ)^3 < ε) :
    ∃ W : Encoder (triple d), F.Accurate w W ε := by
  obtain ⟨W,hW⟩ := F.select_encoder hr hk hη hle P V ha hV hc
  exact ⟨W,F.accurate_of_empirical ht hw (add_nonneg hδ hη) hε W hW⟩

end Tests
end
end SingleCopyGisin.Svetlichny
