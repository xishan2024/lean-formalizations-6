module

public import PrivateFourPartyCapLocality
public import SvetlichnyAreas

@[expose] public section

namespace SingleCopyGisin.Svetlichny.PrivateFourParty
open scoped BigOperators
open Sphere
noncomputable section

def SignedWindow.around (z : Vec) (r : ℝ) : SignedWindow where
  lowPlus i := max (-1) (-z i-r)
  highPlus i := min 1 (-z i+r)
  lowMinus i := max (-1) (z i-r)
  highMinus i := min 1 (z i+r)
  plusLow _ := le_max_left _ _
  plusHigh _ := min_le_left _ _
  minusLow _ := le_max_left _ _
  minusHigh _ := min_le_left _ _

theorem SignedWindow.around_covers (z v : Sphere) (r : ℝ) (hr : 0 ≤ r)
    (hc : square z v ≤ r^2) :
    (SignedWindow.around z.val r).covers v.val := by
  intro i
  have he : (z.val i - v.val i)^2 ≤ square z v :=
    Finset.single_le_sum (f := fun j => (z.val j - v.val j)^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  obtain ⟨hle,hge⟩ := abs_le.mp (abs_le_of_sq_le_sq (he.trans hc) hr)
  obtain ⟨hv₁,hv₂⟩ := abs_le.mp (unit_component_le v.val v.property i)
  dsimp [SignedWindow.around]
  refine ⟨max_le (by linarith) (by linarith), le_min (by linarith) (by linarith),
    max_le hv₁ (by linarith), le_min hv₂ (by linarith)⟩

theorem SignedWindow.around_covers_center (z : Sphere) (r : ℝ) (hr : 0 ≤ r) :
    (SignedWindow.around z.val r).covers z.val :=
  SignedWindow.around_covers z z r hr (by rw [Sphere.refl]; exact sq_nonneg _)

theorem SignedWindow.around_width (z : Sphere) (r : ℝ) :
    axisWidth (SignedWindow.around z.val r) ≤ 24*r := by
  have hs (e : Axis) :
      2*(axisHigh (.around z.val r) e - axisLow (.around z.val r) e) ≤ 4*r := by
    rcases e with ⟨i,d⟩
    cases d
    · have h₀ := min_le_right (1:ℝ) (z.val i+r)
      have h₁ := le_max_right (-1:ℝ) (z.val i-r)
      change 2*(min 1 (z.val i+r)-max (-1) (z.val i-r)) ≤ _
      linarith
    · have h₀ := min_le_right (1:ℝ) (-z.val i+r)
      have h₁ := le_max_right (-1:ℝ) (-z.val i-r)
      change 2*(min 1 (-z.val i+r)-max (-1) (-z.val i-r)) ≤ _
      linarith
  calc
    _ ≤ ∑ _e : Axis, 4*r := Finset.sum_le_sum fun e _ => hs e
    _ = _ := by
      simp [Axis,nsmul_eq_mul]
      ring

/-- The center set of a broad finite packing has a uniformly positive
amount of weight in every disk of fixed radius, if tested against the
existing rotation lower-area certificate. -/
theorem BroadCap.disk_mass_of_lower {a : ℝ} (P : Packing square a) (ha : 0 < a)
    {w : P.points → ℝ} (hL : Rotation.Lower (BroadCap.windows P ha) w)
    (κ : ℕ) (hκ : 0 < κ)
    (hsmall : 80*a + 26/(κ:ℝ)^2 ≤ 1/40000)
    (D : ∀ i : P.points, AdjacentDisks i.val) (i : P.points) (d : Bool) :
    1 ≤ (Fintype.card (Sphere.Tag κ):ℝ)*diskWeight w (fun j => j.val) D i d := by
  classical
  let C := (D i).center d
  let T : Finset P.points := Finset.univ.filter (fun j : P.points => (D i).disk d j.val)
  have hT (x : Sphere) (hx : square x C ≤ 13/(κ:ℝ)^2) :
      1 ≤ ∑ j ∈ T, (BroadCap.windows P ha).f j x.val := by
    have hs' (j : P.points) :
        (BroadCap.windows P ha).f j x.val ≠ 0 → j ∈ T := by
      intro h
      have hq := (BroadCap.support_strict P ha j x).1
        (lt_of_le_of_ne ((BroadCap.windows P ha).nonneg j x.val x.property) (Ne.symm h))
      have he := Sphere.triangle C x j.val
      rw [Sphere.symm C x,Sphere.symm x j.val] at he
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      change square C j.val ≤ 1/40000
      rw [show 26/(κ:ℝ)^2 = 2*(13/(κ:ℝ)^2) by ring] at hsmall
      linarith
    have hEq : ∑ j ∈ T, (BroadCap.windows P ha).f j x.val =
        ∑ j, (BroadCap.windows P ha).f j x.val := by
      apply Finset.sum_subset (Finset.subset_univ T)
      intro j _ h
      exact not_not.mp (fun hj => h (hs' j hj))
    rw [hEq,(BroadCap.windows P ha).total _ x.property]
  have he := hL κ hκ C T 1 hT
  rw [diskWeight,← Finset.sum_filter]
  exact he

end
end SingleCopyGisin.Svetlichny.PrivateFourParty
