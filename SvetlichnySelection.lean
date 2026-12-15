module

public import SvetlichnyNet

@[expose] public section

namespace SingleCopyGisin.Svetlichny
open scoped BigOperators
open Distribution
noncomputable section

variable {d n k : ℕ} [NeZero n] {R : Type} [Fintype R] {S : R → Vec → Prop}
variable {w : R → ℝ} {L δ η α : ℝ}

def BoundedSample (s : TripleSample d n) : Prop :=
  ∀ (i : Fin 3) (u : Fin d → ℂ),
    ∑ j, ‖∑ a, (s i j).val a * u a‖^2 ≤ (((2:ℕ) : ℝ)*(n : ℝ)/d) * energy u

def meshError (d k : ℕ) (L : ℝ) :=
  (d : ℝ)^6 * (8*L*((d : ℝ)^3 * (6/(k : ℝ))^2))

namespace Tests
variable (F : Tests S)

theorem along_net (hr : F.Regular L) (hk : 0 < k) (hη : 0 ≤ η) (hle : meshError d k L ≤ η^2)
    (V : Encoder (triple d)) (i : R) {s t : TripleSample d n} (h : Net.code k s = Net.code k t) :
    |empiricalScore V (F.f i) s - empiricalScore V (F.f i) t| ≤ η := by
  let P := Distribution.uniform (Fin 3 → Fin n)
  let g := fun s : TripleSample d n => fun x => score V (F.f i) (select s x)
  have hh (x) : |g s x - g t x| ≤ η := by
    have hl : 0 ≤ L := zero_le_one.trans hr.1
    apply abs_le_of_sq_le_sq _ hη
    refine (F.score_bound hr i V _ _).trans (le_trans ?_ hle)
    unfold meshError
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Net.energy_distance hk h x) (by positivity)) (by positivity)
  change |P.mean (g s) - P.mean (g t)| ≤ η
  rw [mean,mean,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ (P.mean_const η).le)
  apply Finset.sum_le_sum
  intro x _
  rw [← mul_sub,abs_mul,abs_of_nonneg (P.nonneg x)]
  exact mul_le_mul_of_nonneg_left (hh x) (P.nonneg x)

theorem select_encoder (hr : F.Regular L) (hk : 0 < k) (hη : 0 ≤ η)
    (hle : meshError d k L ≤ η^2) {A : Type} [Fintype A] (P : Distribution A)
    (V : A → Encoder (triple d)) (ha : 0 ≤ α)
    (ht : ∀ (s : TripleSample d n), BoundedSample s → ∀ i : R,
      P.prob (fun a => δ < |empiricalScore (V a) (F.f i) s - w i|) ≤ α)
    (hc : (Fintype.card R : ℝ)*(2*k+1:ℝ)^(6*d*n)*α < 1) :
    ∃ W : Encoder (triple d), ∀ s : TripleSample d n, BoundedSample s →
      ∀ i, |empiricalScore W (F.f i) s - w i| ≤ δ + η := by
  classical
  let E := fun p : R × Net.Code d n k => fun a =>
    ∃ s, BoundedSample s ∧ Net.code k s = p.2 ∧
      δ + η < |empiricalScore (V a) (F.f p.1) s - w p.1|
  have hp (p : R × Net.Code d n k) : P.prob (E p) ≤ α := by
    by_cases h : ∃ s, BoundedSample s ∧ Net.code k s = p.2
    · obtain ⟨t,hg,he⟩ := h
      refine le_trans ?_ (ht t hg p.1)
      unfold prob
      apply P.mono
      intro a
      split
      · rename_i h
        obtain ⟨s,_,hs,hbad⟩ := h
        have h' := F.along_net hr hk hη hle (V a) p.1 (hs.trans he.symm)
        have hu := abs_sub_le (empiricalScore (V a) (F.f p.1) s)
          (empiricalScore (V a) (F.f p.1) t) (w p.1)
        rw [ite_eq_left (by linarith : δ < |empiricalScore (V a) (F.f p.1) t - w p.1|)]
      · split <;> norm_num
    · have he (a : A) : ¬ E p a := fun ⟨s,hs,hc,_⟩ => h ⟨s,hs,hc⟩
      unfold prob
      simp only [he,ite_false,mean_const]
      exact ha
  have hsum : ∑ p, P.prob (E p) < 1 := by
    apply lt_of_le_of_lt (Finset.sum_le_sum (fun p _ => hp p))
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_prod,
      Net.card,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using hc
  obtain ⟨a,ha⟩ := P.avoid E hsum
  exact ⟨V a,fun s hs i => le_of_not_gt fun h => ha (i,Net.code k s) ⟨s,hs,rfl,h⟩⟩

end Tests
end
end SingleCopyGisin.Svetlichny
