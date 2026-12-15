module

public import RankEq7Embed
public import RankBornTotal

@[expose] public section

namespace SingleCopyGisin
open scoped BigOperators
open HighRank
variable {k : ℕ}

noncomputable def schmidtMass (p : Fin k → ℝ) (u : Fin k → ℂ) : ℝ :=
  ∑ z, p z * ‖u z‖^2

noncomputable def schmidtCost (p : Fin k → ℝ) (u : Fin k → ℂ) (V : Basis k) (b : Fin k) : ℝ :=
  ∑ y ∈ Finset.univ.erase b,
    ‖ambientDiagInner p (fun x => V.coef x y) u‖^2 / schmidtMass p u

theorem eq7_normsq_mul (z : ℂ) : star z * z = (↑(‖z‖^2) : ℂ) := by
  rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
  rfl

theorem schmidtMass_actual {n : ℕ} {d : Fin n → ℕ} (ψ : PureState d) (i : Fin n)
    (p : Fin (d i) → ℝ)
    (h : ∀ k l, onePartyGram ψ i k l = if k = l then (p k : ℂ) else 0) (u : Fin (d i) → ℂ) :
    contractionWeight ψ i (fun k => star (u k)) = schmidtMass p u := by
  have hh := physical_contractions_inner_of_schmidt ψ i p h u u
  simp_rw [show ∀ j : Fin (d i), star (u j) * ((p j : ℂ) * u j) =
    (p j : ℂ) * (star (u j) * u j) by intro j; ring] at hh
  simp_rw [eq7_normsq_mul,← Complex.ofReal_mul,← Complex.ofReal_sum] at hh
  exact Complex.ofReal_injective hh

theorem schmidtCost_actual {n : ℕ} {d : Fin n → ℕ} (ψ : PureState d) (i : Fin n)
    (p : Fin (d i) → ℝ)
    (h : ∀ k l, onePartyGram ψ i k l = if k = l then (p k : ℂ) else 0)
    (u : Fin (d i) → ℂ) (V : Basis (d i)) (b : Fin (d i)) :
    schmidtCost p u V b = ∑ y ∈ Finset.univ.erase b,
      ‖contractionInner ψ i u (fun x => V.coef x y)‖^2 /
        contractionWeight ψ i (fun k => star (u k)) := by
  rw [schmidtMass_actual ψ i p h u]
  simp [schmidtCost,contractionInner_schmidt ψ i p h]

theorem eq7_embed_mass (p : Fin k → ℝ) (a b : Fin k) (hab : a ≠ b) (u : Fin 2 → ℂ) :
    schmidtMass p (eq7Embed a b u) = p a * ‖u 0‖^2 + p b * ‖u 1‖^2 := by
  unfold schmidtMass
  rw [eq7_sum_two_support a b hab]
  · simp [hab]
  · intro i h₁ h₂
    simp [eq7Embed,h₁,h₂]

theorem eq7_embed_overlap (p : Fin k → ℝ) (a b : Fin k) (hab : a ≠ b) (u v : Fin 2 → ℂ) :
    ambientDiagInner p (eq7Embed a b v) (eq7Embed a b u) =
      star (v 0) * ((p a : ℂ) * u 0) + star (v 1) * ((p b : ℂ) * u 1) := by
  unfold ambientDiagInner
  rw [eq7_sum_two_support a b hab]
  · simp [hab]
  · intro i h₁ h₂
    simp [eq7Embed,h₁,h₂]

theorem eq7_outside_overlap_zero (p : Fin k → ℝ) (a b y : Fin k) (u : Fin 2 → ℂ)
    (h₀ : y ≠ a) (h₁ : y ≠ b) :
    ambientDiagInner p (unitCoord y) (eq7Embed a b u) = 0 := by
  unfold ambientDiagInner
  rw [Finset.sum_eq_single y]
  · simp [unitCoord,eq7Embed,h₀,h₁]
  · intro z _ hz
    simp [unitCoord,hz]
  · simp

theorem schmidtCost_pair (p : Fin k → ℝ) (a b : Fin k) (hab : a ≠ b) (u : Fin 2 → ℂ) (V : Basis 2) :
    schmidtCost p (eq7Embed a b u) (pairBasis a b hab V) a =
      ‖star (V.coef 0 1)*((p a : ℂ)*u 0) + star (V.coef 1 1)*((p b : ℂ)*u 1)‖^2 /
        (p a*‖u 0‖^2 + p b*‖u 1‖^2) := by
  classical
  unfold schmidtCost
  rw [Finset.sum_eq_single b]
  · rw [pairBasis_col_b,eq7_embed_overlap p a b hab,eq7_embed_mass p a b hab]
  · intro y hy hyb
    rw [pairBasis_col_other a b hab V y (Finset.ne_of_mem_erase hy) hyb,
      eq7_outside_overlap_zero p a b y u (Finset.ne_of_mem_erase hy) hyb]
    simp
  · intro H
    exact (H (Finset.mem_erase.mpr ⟨hab.symm,Finset.mem_univ b⟩)).elim

theorem schmidtCost_computational (p : Fin k → ℝ) (a b : Fin k) (hab : a ≠ b)
    (u : Fin 2 → ℂ) :
    schmidtCost p (eq7Embed a b u) (computationalBasis k) a =
      ‖(p b : ℂ)*u 1‖^2/(p a*‖u 0‖^2+p b*‖u 1‖^2) := by
  classical
  unfold schmidtCost
  rw [Finset.sum_eq_single b]
  · rw [eq7_embed_mass p a b hab]
    change ‖ambientDiagInner p (unitCoord b) (eq7Embed a b u)‖^2 / _ = _
    congr 2
    unfold ambientDiagInner
    rw [Finset.sum_eq_single b]
    · simp [unitCoord,hab]
    · intro z _ hz
      simp [unitCoord,hz]
    · simp
  · intro y hy hyb
    change ‖ambientDiagInner p (unitCoord y) (eq7Embed a b u)‖^2 / _ = _
    rw [eq7_outside_overlap_zero p a b y u (Finset.ne_of_mem_erase hy) hyb]
    simp
  · intro H
    exact (H (Finset.mem_erase.mpr ⟨hab.symm,Finset.mem_univ b⟩)).elim

/-- Only the target projector matters for the entire sum of complementary
overlap costs. This lets the physical endpoints reuse the same literal
Schmidt basis, even when an arc's intermediate bases use a different phase. -/
theorem schmidtCost_eq_of_target_ray (p : Fin k → ℝ) (u : Fin k → ℂ)
    (V W : Basis k) (a b : Fin k)
    (h : (fun x => V.coef x a) = (fun x => W.coef x b)) :
    schmidtCost p u V a = schmidtCost p u W b := by
  classical
  have P (V : Basis k) : (∑ y, ‖ambientDiagInner p (fun x => V.coef x y) u‖^2) =
      ∑ z, ‖(p z : ℂ) * u z‖^2 := by
    let M (y z : Fin k) := star (V.coef z y)
    have hM (z w : Fin k) : (∑ y, star (M y z) * M y w) = if z = w then 1 else 0 := by
      simpa only [M,star_star] using rank_basis_row_inner V z w
    exact rankLeafAmplitude_parseval M (fun z => (p z : ℂ)*u z) hM
  have S (V : Basis k) (j : Fin k) :
      schmidtCost p u V j =
        ((∑ z, ‖(p z : ℂ)*u z‖^2) - ‖ambientDiagInner p (fun x => V.coef x j) u‖^2) /
          schmidtMass p u := by
    unfold schmidtCost
    rw [← Finset.sum_div, ← P V]
    congr 1
    exact (eq_sub_of_add_eq (Finset.sum_erase_add (Finset.univ : Finset (Fin k))
      (fun y => ‖ambientDiagInner p (fun x => V.coef x y) u‖^2) (Finset.mem_univ j)))
  rw [S V a,S W b,h]

end SingleCopyGisin
#print axioms SingleCopyGisin.schmidtCost_actual
#print axioms SingleCopyGisin.schmidtCost_pair
#print axioms SingleCopyGisin.schmidtCost_eq_of_target_ray
