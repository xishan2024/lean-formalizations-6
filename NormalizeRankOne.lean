module

public import OrthogonalRootFrames
public import PencilOutputBasis

@[expose] public section

namespace SingleCopyGisin.PairPencil
open scoped BigOperators Matrix

theorem nonzero_rank_one_factors (X : Mat2) (hd : minor2 X = 0) (hn : X ≠ 0) :
    ∃ a b : Fin 2 → ℂ, a ≠ 0 ∧ b ≠ 0 ∧ ∀ i j, X i j = a i * b j := by
  have hP : ∃ i j, X i j ≠ 0 := by
    by_contra! hz
    apply hn
    ext i j
    exact hz i j
  obtain ⟨i,j,hij⟩ := hP
  let a (p : Fin 2) := X p j
  let b (q : Fin 2) := X i q / X i j
  refine ⟨a,b,?_,?_,?_⟩
  · intro h
    apply hij
    exact congrFun h i
  · intro h
    have H : b j = 0 := congrFun h j
    simp [b,hij] at H
  intro p q
  have H : X p q * X i j = X p j * X i q := by
    have e : X 0 0 * X 1 1 = X 0 1 * X 1 0 := sub_eq_zero.mp hd
    fin_cases p <;> fin_cases q <;> fin_cases i <;> fin_cases j <;> simp_all [mul_comm]
  change X p q = X p j * (X i q / X i j)
  rw [← mul_div_assoc]
  exact (eq_div_iff hij).2 H

noncomputable def orthComp (a : Fin 2 → ℂ) (j : Fin 2) : ℂ :=
    if j=0 then -star (a 1) else star (a 0)

theorem orthComp_ne_zero (a : Fin 2 → ℂ) (hn : a ≠ 0) : orthComp a ≠ 0 := by
  intro hh
  apply hn
  have h0 : orthComp a 1 = 0 := congrFun hh 1
  have h1 : orthComp a 0 = 0 := congrFun hh 0
  funext i
  fin_cases i
  · simpa [orthComp] using h0
  · simpa [orthComp] using h1

theorem gram_row_ne {A : Fin 2 → Fin 2 → ℂ} (j : Fin 2) (hn : A j ≠ 0) :
    gram A j j ≠ 0 := by
  intro hh
  apply hn
  rw [gram_diagonal_real] at hh
  have hs : ∑ k, Complex.normSq (A j k) = 0 := by exact_mod_cast hh
  have H := Finset.sum_eq_zero_iff_of_nonneg
    (fun k (_ : k ∈ (Finset.univ : Finset (Fin 2))) => Complex.normSq_nonneg (A j k))
  funext k
  exact Complex.normSq_eq_zero.mp (H.mp hs k (Finset.mem_univ _))

theorem unitary_sends_to_first (a : Fin 2 → ℂ) (hn : a ≠ 0) :
    ∃ U : Mat2, Uᴴ * U = 1 ∧ ∃ x : ℂ, x ≠ 0 ∧
      ∀ i, (∑ j, U i j * a j) = if i = 0 then x else 0 := by
  let A (i : Fin 2) := if i = 0 then a else orthComp a
  have hA : ∀ j, gram A j j ≠ 0 := by
    intro j
    apply gram_row_ne
    fin_cases j
    · simpa [A] using hn
    · simpa [A] using orthComp_ne_zero a hn
  have hG : gram A 0 1 = 0 := by
    simp [gram,A,orthComp,Fin.sum_univ_two]
    ring
  obtain ⟨V, hV⟩ := orthogonal_normalized_root_frame A hA hG
  let U : Mat2 := fun i j => star (V.coef j i)
  refine ⟨U, mul_eq_one_comm.mpr ?_, (rootRayLength A 0 : ℂ), ?_,?_⟩
  · ext i j
    rw [Matrix.mul_apply,Matrix.one_apply]
    change (∑ z, star (V.coef z i) * star (star (V.coef z j))) = _
    simp only [star_star]
    exact V.inner i j
  · exact_mod_cast (rootRayLength_pos A hA 0).ne'
  · intro i
    simpa [U,A] using hV i 0

theorem unitary_normalize_rank_one
    (M : Mat2) (hd : minor2 M = 0) (hn : M ≠ 0) :
    ∃ U V : Mat2, Uᴴ*U=1 ∧ Vᴴ*V=1 ∧ ∃ α : ℂ, α ≠ 0 ∧
      ∀ a b, (∑ i, ∑ j, U a i * V b j * M i j) =
        if a = 0 ∧ b = 0 then α else 0 := by
  obtain ⟨x,y,hx,hy,hM⟩ := nonzero_rank_one_factors M hd hn
  obtain ⟨U,hU,α,hα,hUx⟩ := unitary_sends_to_first x hx
  obtain ⟨V,hV,β,hβ,hVy⟩ := unitary_sends_to_first y hy
  refine ⟨U,V,hU,hV,α*β,mul_ne_zero hα hβ,?_⟩
  intro a b
  calc
    _ = (∑ i,U a i*x i)*(∑ j,V b j*y j) := by
      simp only [hM,Fin.sum_univ_two]
      ring
    _ = _ := by rw [hUx,hVy]; split_ifs <;> simp_all

end SingleCopyGisin.PairPencil
#print axioms SingleCopyGisin.PairPencil.unitary_normalize_rank_one
