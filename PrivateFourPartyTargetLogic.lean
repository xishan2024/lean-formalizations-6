module

public import PrivateFourPartyPositiveTests
public import PrivateFourPartyLip

@[expose] public section

namespace SingleCopyGisin.Svetlichny.PrivateFourParty
open scoped BigOperators Topology
open Filter Sphere
noncomputable section
variable {J : Type} [Fintype J] [Nonempty J]

def standardFrame (n : ℕ) : Frame (Fin n) (Fin n) where
  row a i := if i = a then 1 else 0
  complete i j := by
    calc
      (∑ a : Fin n, star (if i = a then (1 : ℂ) else 0) * (if j = a then 1 else 0)) =
          ∑ a : Fin n, if a = i then (if i = j then 1 else 0) else 0 := by
        apply Finset.sum_congr rfl
        intro a _
        by_cases h : a = i
        · subst a
          by_cases h' : i = j
          · subst j; simp
          · simp [h',Ne.symm h']
        · simp [h,Ne.symm h]
      _ = _ := by simp

theorem PositiveTargets.ensemble_linear {f : J → Vec → ℝ} (T : PositiveTargets f)
    (c : J → ℝ) (k : ℝ)
    (hc : ∀ (B : Type) [Fintype B] (M : Ensemble B), ∑ i, c i*signedAverage M (f i) = k) :
    ∑ i, c i*T.μ i = k := by
  by_contra hn
  let L := 1+∑ i, |c i|
  have hL : 0 < L := by dsimp [L]; positivity
  let e := |∑ i, c i*T.μ i-k|
  have he : 0 < e := abs_pos.mpr (sub_ne_zero.mpr hn)
  let ε := e/(2*L)
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨a₀,ha₀⟩ := eventually_atTop.mp (T.accurate ε hε)
  let a := 2*(a₀+1)
  have ha : a₀ ≤ a := by dsimp [a]; omega
  have ha' : Even a := by simp [a]
  obtain ⟨V,U,hU,hVU,hG⟩ := ha₀ a ha ha'
  let B := fun (_ : Fin 3) => Fin (a^2)
  let N := fun (_ : Fin 3) => standardFrame (a^2)
  let M := transposeBloch (compress V (productFrame N))
  have hε' (i : J) : |signedAverage M (f i)-T.μ i| < ε :=
    hG V hVU B N i
  have hp := hc _ M
  have hsum : e ≤ (∑ i, |c i|)*ε := by
    change |∑ i, c i*T.μ i-k| ≤ _
    rw [← hp,← Finset.sum_sub_distrib,Finset.sum_mul]
    have hh (i : J) : c i*T.μ i - c i*signedAverage M (f i) =
        c i*(T.μ i-signedAverage M (f i)) := by ring
    simp only [hh]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp only [abs_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (hε' i).le (abs_nonneg _)
  have hle : (∑ i, |c i|)*ε ≤ L*ε :=
    mul_le_mul_of_nonneg_right (show ∑ i, |c i| ≤ L by dsimp [L]; linarith) hε.le
  have hh : ε*(2*L) = e := div_mul_cancel₀ _ (by positivity)
  nlinarith [hsum.trans hle]

/-- A test that is positive at one direction has a strictly positive
common target. This is what keeps the normalized overlap columns
uniformly away from zero even as the measurement menu changes. -/
theorem PositiveTargets.positive_at {f : J → Vec → ℝ} (T : PositiveTargets f)
    (i : J) (z : Sphere) (hp : 0 < f i z.val) (L : ℝ) (hL : 0 ≤ L)
    (h : CapLip (f i) L) :
    0 < T.μ i := by
  let r := f i z.val/(2*(1+L))
  have hr : 0 < r := div_pos hp (by linarith)
  obtain ⟨κ,hκ⟩ := exists_nat_gt (13/r^2+1)
  have hk : 0 < κ := by
    exact_mod_cast (lt_trans (by positivity) hκ : (0:ℝ) < κ)
  have hκ' : (1:ℝ) ≤ κ := by exact_mod_cast hk
  have hex : 13/(κ:ℝ)^2 ≤ r^2 := by
    apply (div_le_iff₀ (by positivity)).2
    have he := (div_lt_iff₀ (pow_pos hr 2)).mp (show 13/r^2 < (κ:ℝ) by linarith)
    nlinarith [mul_le_mul_of_nonneg_right (show (κ:ℝ) ≤ κ^2 by nlinarith) (sq_nonneg r)]
  have hg (x : Sphere) (hx : square x z ≤ 13/(κ:ℝ)^2) :
      f i z.val/2 ≤ ∑ j ∈ ({i} : Finset J), f j x.val := by
    rw [Finset.sum_singleton]
    have hs : Real.sqrt (square x z) ≤ r := by
      rw [Real.sqrt_le_iff]
      exact ⟨hr.le,hx.trans hex⟩
    have hh := (abs_le.mp (h x z)).1
    have hrr : r*(2*(1+L)) = f i z.val := div_mul_cancel₀ _ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hs hL]
  have hh := T.lower κ hk z {i} (f i z.val/2) hg
  rw [Finset.sum_singleton] at hh
  have hp' : 0 < (Fintype.card (Tag κ):ℝ)*T.μ i :=
    lt_of_lt_of_le (by positivity : 0 < f i z.val / 2) hh
  exact pos_of_mul_pos_right hp' (by positivity)

end
end SingleCopyGisin.Svetlichny.PrivateFourParty
