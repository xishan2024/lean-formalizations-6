module

public import PrivateFourPartyBumps
public import PrivateFourPartyPositiveTests

@[expose] public section

namespace SingleCopyGisin.Svetlichny.PrivateFourParty
open scoped BigOperators
open Sphere
noncomputable section

def CapLip (f : Vec → ℝ) (L : ℝ) : Prop :=
  ∀ t v : Sphere, |f t.val - f v.val| ≤ L*Real.sqrt (square t v)

theorem capLip_of_squared (f : Vec → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (h : ∀ t v : Sphere, (f t.val-f v.val)^2 ≤ L*square t v) :
    CapLip f (Real.sqrt L) := by
  intro t v
  have hh : 0 ≤ Real.sqrt L * Real.sqrt (square t v) := by positivity
  apply abs_le_of_sq_le_sq _ hh
  rw [mul_pow,Real.sq_sqrt hL,Real.sq_sqrt (Sphere.nonneg t v)]
  exact h t v

theorem CapLip.squared {f : Vec → ℝ} {L : ℝ} (h : CapLip f L) (_hL : 0 ≤ L) :
    ∀ t v : Sphere, (f t.val-f v.val)^2 ≤ L^2*square t v := by
  intro t v
  have hh := pow_le_pow_left₀ (abs_nonneg _) (h t v) 2
  simpa only [sq_abs,mul_pow,Real.sq_sqrt (Sphere.nonneg t v)] using hh

theorem capLip_min {f g : Vec → ℝ} {A B : ℝ} (hf : CapLip f A) (hg : CapLip g B)
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    CapLip (fun v => min (f v) (g v)) (A+B) := by
  intro t v
  have ht := abs_le.mp (hf t v)
  have hv := abs_le.mp (hg t v)
  have h0 := mul_nonneg hA (Real.sqrt_nonneg (square t v))
  have h1 := mul_nonneg hB (Real.sqrt_nonneg (square t v))
  rw [abs_le,add_mul]
  simp only [min_def]
  split_ifs <;> constructor <;> linarith

theorem capLip_mul {f g : Vec → ℝ} {A B : ℝ} (hf : CapLip f A) (hg : CapLip g B)
    (hf₀ : ∀ t : Sphere, |f t.val| ≤ 1) (hg₀ : ∀ t : Sphere, |g t.val| ≤ 1) :
    CapLip (fun v => f v*g v) (A+B) := by
  intro t v
  have he : f t.val*g t.val - f v.val*g v.val =
      f t.val*(g t.val-g v.val) + (f t.val-f v.val)*g v.val := by ring
  rw [he,add_comm A B,add_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (hf₀ t)).trans (hg t v))
    ((mul_le_of_le_one_right (abs_nonneg _) (hg₀ v)).trans (hf t v))

theorem capLip_div {f : Vec → ℝ} {A : ℝ} (h : CapLip f A) (c : ℝ) (hc : 0 < c) :
    CapLip (fun v => f v/c) (A/c) := by
  intro t v
  rw [← sub_div,abs_div,abs_of_pos hc,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (h t v) hc.le

theorem capLip_shifted_coordinate (i : Fin 3) :
    CapLip (fun v => (1+v i)/2) (1/2) := by
  have h : CapLip (fun v => 1+v i) 1 := by
    intro t v
    have he : (t.val i-v.val i)^2 ≤ square t v :=
      Finset.single_le_sum (f := fun j => (t.val j-v.val j)^2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    rw [one_mul,show 1+t.val i-(1+v.val i) = t.val i-v.val i by ring]
    exact abs_le_of_sq_le_sq (he.trans_eq (Real.sq_sqrt (Sphere.nonneg t v)).symm)
      (Real.sqrt_nonneg _)
  exact capLip_div h 2 (by norm_num)

theorem capLip_overlapHat (z : Sphere) (r : ℝ) (hr : 0 < r) :
    CapLip (overlapHat z r) (2/r) := by
  intro t v
  have h := abs_le_of_sq_le_sq ((Sphere.projection z t v).trans_eq
    (Real.sq_sqrt (Sphere.nonneg t v)).symm) (Real.sqrt_nonneg _)
  have h' : |(1-square z t/r) - (1-square z v/r)| ≤ (2/r)*Real.sqrt (square t v) := by
    rw [show (1-square z t/r)-(1-square z v/r) =
      (2*(dot z.val t.val-dot z.val v.val))/r by rw [Sphere.inner,Sphere.inner]; ring]
    rw [abs_div,abs_of_pos hr,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith) hr.le
  change |max (1-square z t/r) 0 - max (1-square z v/r) 0| ≤ _
  have he := abs_le.mp h'
  have hh : 0 ≤ (2/r)*Real.sqrt (square t v) := by positivity
  rw [abs_le]
  simp only [max_def]
  split_ifs <;> constructor <;> linarith

theorem reservedBump_lip {I : Type} [Fintype I] (f : I → Vec → ℝ)
    (z : I → I → Fin 4 → Sphere) (r : I → I → ℝ)
    (hr : ∀ i j, 0 < r i j) (hn : ∀ (i : I) (v : Sphere), 0 ≤ f i v.val ∧ f i v.val ≤ 1)
    (L : ℝ) (hL : 0 ≤ L) (hLips : ∀ i, CapLip (f i) L)
    (i j : I) (k : Fin 4) :
    CapLip (reservedBump f z r i j k) ((L+L+2/r i j)/(4*(Fintype.card I:ℝ))) := by
  have : Nonempty I := ⟨i⟩
  have h₁ := capLip_min (hLips i) (hLips j) hL hL
  have h₂ : ∀ t : Sphere, |min (f i t.val) (f j t.val)| ≤ 1 := by
    intro t
    rw [abs_of_nonneg (le_min (hn i t).1 (hn j t).1)]
    exact (min_le_left _ _).trans (hn i t).2
  have h₃ : ∀ t : Sphere, |overlapHat (z i j k) (r i j) t.val| ≤ 1 := fun t =>
    (abs_of_nonneg (overlapHat_nonneg _ _ _)).trans_le (overlapHat_bound _ _ _ (hr i j))
  exact capLip_div (capLip_mul h₁ (capLip_overlapHat _ _ (hr i j)) h₂ h₃) _
    (by positivity)

end
end SingleCopyGisin.Svetlichny.PrivateFourParty
