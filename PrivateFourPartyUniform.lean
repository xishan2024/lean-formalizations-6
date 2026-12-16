module

public import SvetlichnyAreas
public import SvetlichnyUniform

@[expose] public section

namespace SingleCopyGisin.Svetlichny.PrivateFourParty
open scoped BigOperators
open Filter
noncomputable section

variable {J : Type} [Fintype J] [Nonempty J]

/-- A finite collection of signed, bounded tests (e.g. cap mass, cap Bloch
coordinates, and four overlap-bump moments) is a single ordinary test
system after complementary positive encoding. -/
def signedTestSystem (f : J → Vec → ℝ)
    (hb : ∀ j v, dot v v = 1 → |f j v| ≤ 1) :
    Tests (fun (_ : J × Bool) (_ : Vec) => True) where
  edge := fun _ _ => True
  refl := fun _ => trivial
  symm := fun _ _ _ => trivial
  root := (Classical.choice inferInstance,false)
  connected := fun _ => Relation.ReflTransGen.single trivial
  f i v := (1 + if i.2 then f i.1 v else -(f i.1 v))/(2*(Fintype.card J : ℝ))
  nonneg i v hv := by
    apply div_nonneg _ (by positivity)
    obtain ⟨h₁,h₂⟩ := abs_le.mp (hb i.1 v hv)
    split <;> linarith
  total v hv := by
    rw [Fintype.sum_prod_type]
    have hcard : (Fintype.card J : ℝ) ≠ 0 := by positivity
    simp only [Fintype.sum_bool, Bool.false_eq_true, ite_false, ite_true]
    have e (j : J) :
        (1 + f j v) / (2*(Fintype.card J : ℝ)) +
          (1 + -(f j v)) / (2*(Fintype.card J : ℝ)) = (Fintype.card J : ℝ)⁻¹ := by
      field_simp
      ring
    simp_rw [e]
    simp [hcard]
  support := fun _ _ _ _ _ _ => trivial

theorem signedTestSystem_regular (f : J → Vec → ℝ)
    (hb : ∀ j v, dot v v = 1 → |f j v| ≤ 1) {L : ℝ} (hL : 1 ≤ L)
    (hreg : ∀ j t v, dot t t = 1 → dot v v = 1 →
      (f j t - f j v)^2 ≤ L * distSq t v) :
    (signedTestSystem f hb).Regular L := by
  refine ⟨hL,?_⟩
  intro ⟨j,s⟩ t v ht hv
  let C := 2*(Fintype.card J : ℝ)
  have hC : 1 ≤ C := by
    have h : (1 : ℝ) ≤ Fintype.card J := by exact_mod_cast Fintype.card_pos (α := J)
    dsimp [C]
    linarith
  have hC' : 0 < C^2 := pow_pos (zero_lt_one.trans_le hC) _
  have hbnd : 1 ≤ C^2 := one_le_pow₀ hC
  have hd : 0 ≤ L*distSq t v := mul_nonneg (by linarith)
    (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have h := hreg j t v ht hv
  have he (z : ℝ) : z^2/C^2 ≤ L*distSq t v ↔ z^2 ≤ L*distSq t v*C^2 :=
    div_le_iff₀ hC'
  have hh : (f j t-f j v)^2 ≤ L*distSq t v*C^2 :=
    h.trans (le_mul_of_one_le_right hd hbnd)
  cases s
  · change (((1 + -f j t)/C) - ((1 + -f j v)/C))^2 ≤ _
    rw [← sub_div,div_pow]
    apply (he _).2
    convert hh using 1
    ring
  · change (((1 + f j t)/C) - ((1 + f j v)/C))^2 ≤ _
    rw [← sub_div,div_pow]
    apply (he _).2
    convert hh using 1
    ring

def signedAverage {B : Type} [Fintype B] (N : Ensemble B) (f : Vec → ℝ) :=
  ∑ b, N.p b * f (N.t b)

theorem signedAverage_encode {B : Type} [Fintype B] (N : Ensemble B)
    (f : J → Vec → ℝ) (hb : ∀ j v, dot v v = 1 → |f j v| ≤ 1) (j : J) :
    (signedTestSystem f hb).average N (j,true) =
      (1+signedAverage N (f j))/(2*(Fintype.card J : ℝ)) := by
  change (∑ b, N.p b * ((1 + f j (N.t b))/(2*(Fintype.card J : ℝ)))) = _
  simp only [← mul_div_assoc,← Finset.sum_div,mul_add,mul_one,Finset.sum_add_distrib,N.total,signedAverage]

/-- One sufficiently large encoder approximates all signed tests at once,
uniformly over all finite product frames. The same fixed target numbers
work at every requested tolerance. -/
theorem uniform_signed_tests (f : J → Vec → ℝ)
    (hb : ∀ j v, dot v v = 1 → |f j v| ≤ 1) {L : ℝ} (hL : 1 ≤ L)
    (hreg : ∀ j t v, dot t t = 1 → dot v v = 1 →
      (f j t - f j v)^2 ≤ L * distSq t v) :
    ∃ μ : J → ℝ, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ a : ℕ in atTop, Even a → ∃ V : Encoder (triple (a^2)),
        ∀ (B : Fin 3 → Type) [∀ i, Fintype (B i)]
          (M : ∀ i, Frame (Fin (a^2)) (B i)) (j : J),
        |signedAverage (transposeBloch (compress V (productFrame M))) (f j) - μ j| < ε := by
  let T := signedTestSystem f hb
  obtain ⟨w,hlim,hw,_,_⟩ := Rotation.areas T
  let C := 2*(Fintype.card J : ℝ)
  have hC : 0 < C := by dsimp [C]; positivity
  let μ := fun j => C*w (j,true)-1
  refine ⟨μ,?_⟩
  intro ε hε
  filter_upwards [Rotation.accurate T (signedTestSystem_regular f hb hL hreg)
    hw hlim (ε/C) (div_pos hε hC)] with a h ha
  obtain ⟨V,hV⟩ := h ha
  refine ⟨V,?_⟩
  intro B _ M j
  have g := hV B M (j,true)
  rw [signedAverage_encode] at g
  change |(1 + signedAverage (transposeBloch (compress V (productFrame M))) (f j))/C -
    w (j,true)| < ε/C at g
  rw [← mul_div_cancel_left₀ (w (j,true)) hC.ne', ← sub_div,abs_div,abs_of_pos hC,
    div_lt_div_iff_of_pos_right hC] at g
  dsimp [μ]
  convert g using 2
  ring

end
end SingleCopyGisin.Svetlichny.PrivateFourParty
