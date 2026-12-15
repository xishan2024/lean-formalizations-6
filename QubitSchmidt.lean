module

public import PhysicalPairChart
public import RankSpectral

@[expose] public section

namespace SingleCopyGisin
open scoped Matrix BigOperators ComplexOrder

private theorem two_swap_index (i : Fin 2) :
    Equiv.swap 0 1 i = 1-i := by fin_cases i <;> decide

/-- Diagonalize the positive conditional row Gram matrix and label the
    larger eigenvalue 0; degeneracy permits either eigenbasis. -/
theorem sorted_qubit_gram (M : Matrix (Fin 2) (Fin 2) ℂ) (hdet : M.det ≠ 0) :
    ∃ (U : Basis 2) (p : Fin 2 → ℝ),
      (∀ i, 0 < p i) ∧ p 1 ≤ p 0 ∧
      ((Matrix.of U.coef)ᴴ) * (M*Mᴴ) * Matrix.of U.coef =
        Matrix.diagonal (fun i => (p i : ℂ)) := by
  classical
  let G := M*Mᴴ
  let hG := Matrix.posSemidef_self_mul_conjTranspose M
  let hH := hG.isHermitian
  let U₀ := basisOfOrthonormal hH.eigenvectorBasis
  let p₀ := hH.eigenvalues
  have hd : G.det ≠ 0 := by
    dsimp [G]
    rw [Matrix.det_mul,Matrix.det_conjTranspose]
    exact mul_ne_zero hdet (star_ne_zero.mpr hdet)
  have ppos (i : Fin 2) : 0 < p₀ i := by
    refine lt_of_le_of_ne (hG.eigenvalues_nonneg i) ?_
    intro h
    apply hd
    rw [hH.det_eq_prod_eigenvalues]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    change (p₀ i : ℂ) = 0
    rw [← h]
    simp
  have hU₀ : ((Matrix.of U₀.coef)ᴴ) * G * Matrix.of U₀.coef =
      Matrix.diagonal (fun i => (p₀ i : ℂ)) := by
    have hdiag := hH.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at hdiag
    exact hdiag
  by_cases ho : p₀ 1 ≤ p₀ 0
  · exact ⟨U₀,p₀,ppos,ho,hU₀⟩
  · let U := swappedQubitBasis U₀
    let p : Fin 2 → ℝ := fun i => p₀ (Equiv.swap 0 1 i)
    refine ⟨U,p,(fun i => ppos _),?_,?_⟩
    · simp [p, Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact (lt_of_not_ge ho).le
    · ext i j
      have H := congrFun (congrFun hU₀ (Equiv.swap 0 1 i)) (Equiv.swap 0 1 j)
      simpa [G,U,swappedQubitBasis, Matrix.mul_apply,Matrix.conjTranspose_apply,p,
        Matrix.diagonal_apply,(Equiv.swap (0 : Fin 2) 1).injective.eq_iff] using H

noncomputable def qubit_bipartite_transform
    (M : Matrix (Fin 2) (Fin 2) ℂ) (U V : Basis 2) (a b : Fin 2) : ℂ :=
  ∑ k : Fin 2, ∑ l : Fin 2, star (U.coef k a) * star (V.coef l b) * M k l

theorem qubit_matrix_schmidt (M : Matrix (Fin 2) (Fin 2) ℂ) (hdet : M.det ≠ 0) :
    ∃ (U V : Basis 2) (p : Fin 2 → ℝ), 0 < p 1 ∧ p 1 ≤ p 0 ∧
      ∀ a b, qubit_bipartite_transform M U V a b =
        if a = b then (Real.sqrt (p b) : ℂ) else 0 := by
  classical
  obtain ⟨U,p,hp,ho,hU⟩ := sorted_qubit_gram M hdet
  let C : Matrix (Fin 2) (Fin 2) ℂ := ((Matrix.of U.coef)ᴴ) * M
  have hC : C*Cᴴ = Matrix.diagonal (fun i => (p i : ℂ)) := by
    dsimp [C]
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ M Mᴴ]
    exact hU
  have cprod (a b : Fin 2) : ∑ y, C a y * star (C b y) =
      if a = b then (p a : ℂ) else 0 := by
    simpa [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.diagonal_apply] using
      congrFun (congrFun hC a) b
  let r (i : Fin 2) := (Real.sqrt (p i) : ℂ)
  have rne (i : Fin 2) : r i ≠ 0 := by dsimp [r]; exact_mod_cast (Real.sqrt_pos.mpr (hp i)).ne'
  have rstar (i : Fin 2) : star (r i) = r i := Complex.conj_ofReal _
  have rsq (i : Fin 2) : r i * r i = p i := by
    dsimp [r]
    rw [← pow_two,← Complex.ofReal_pow,Real.sq_sqrt (hp i).le]
  let V : Basis 2 := {
    coef := fun y i => C i y / r i
    inner := by
      intro a b
      simp_rw [star_div₀,rstar,div_mul_div_comm,← Finset.sum_div]
      have h := cprod b a
      simp_rw [mul_comm (C b _)] at h
      rw [h]
      by_cases he : a = b
      · subst b; simp [rsq,rne,(hp a).ne']
      · simp [he,Ne.symm he] }
  refine ⟨U,V,p,hp 1,ho,?_⟩
  intro a b
  have hd :
      qubit_bipartite_transform M U V a b = ∑ l, C a l * star (V.coef l b) := by
    unfold qubit_bipartite_transform
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    simp only [C,Matrix.mul_apply,Matrix.conjTranspose_apply]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    change star (U.coef k a) * star (V.coef l b) * M k l = star (U.coef k a) * M k l * star (V.coef l b)
    ring
  rw [hd]
  change (∑ l, C a l * star (C b l / r b)) = _
  simp_rw [star_div₀,rstar,← mul_div_assoc,← Finset.sum_div]
  rw [cprod a b]
  by_cases h : a = b
  · subst b
    simp [← rsq, rne, r]
  · simp [h]

namespace PairFrame
theorem nonempty_chart_of_det (F : QubitFrame n) (ψ : QubitState n)
    (h : Matrix.det (fun a b => F.pairAmplitude ψ (computationalBasis 2) (computationalBasis 2) a b) ≠ 0) :
    Nonempty (PairSchmidtChart F (born ψ)) := by
  let M : Matrix (Fin 2) (Fin 2) ℂ :=
    fun a b => F.pairAmplitude ψ (computationalBasis 2) (computationalBasis 2) a b
  obtain ⟨L,R,p,hp,ho,hdiag⟩ := qubit_matrix_schmidt M h
  refine ⟨F.chartOfDiagonal ψ L R p hp ho (fun a b => ?_)⟩
  have H := F.pairAmplitude_change_basis ψ (computationalBasis 2) (computationalBasis 2) L R a b
  have hLeft (V : Basis 2) : basisComp (computationalBasis 2) V = V := by
    have H : (basisComp (computationalBasis 2) V).coef = V.coef := by
      funext i j
      simp [basisComp,computationalBasis,HighRank.unitCoord,ite_mul]
    cases V with
    | mk v h =>
      generalize hW : basisComp (computationalBasis 2) {coef := v, inner := h} = W at H ⊢
      cases W
      cases H
      rfl
  rw [hLeft,hLeft] at H
  exact H.trans (hdiag a b)
end PairFrame
end SingleCopyGisin

#print axioms SingleCopyGisin.PairFrame.nonempty_chart_of_det
