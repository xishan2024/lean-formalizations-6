module

public import RankHighComplete

@[expose] public section

namespace SingleCopyGisin
open HighRank
open scoped BigOperators
variable {n : ℕ} {d : Fin n → ℕ}

theorem gram_diag_eq_sliceMass (ψ : PureState d) (i : Fin n) (p : Fin (d i) → ℝ)
    (hp : ∀ k l, onePartyGram ψ i k l = if k = l then (p k : ℂ) else 0)
    (j : Fin (d i)) :
    p j = ∑ z : RWord d i, ‖ψ.amp (joinAt (D := fun j => Fin (d j)) i j z)‖^2 := by
  have H := hp j j
  simp only [if_pos rfl,onePartyGram,eq7_normsq_mul,← Complex.ofReal_sum] at H
  exact (Complex.ofReal_injective H).symm

theorem gram_diag_null_slice (ψ : PureState d) (i : Fin n) (p : Fin (d i) → ℝ)
    (hp : ∀ k l, onePartyGram ψ i k l = if k = l then (p k : ℂ) else 0)
    (j : Fin (d i)) (hj : p j = 0) (z : RWord d i) :
    ψ.amp (joinAt (D := fun j => Fin (d j)) i j z) = 0 := by
  have H : ‖ψ.amp (joinAt (D := fun j => Fin (d j)) i j z)‖^2 ≤
      ∑ w : RWord d i, ‖ψ.amp (joinAt (D := fun j => Fin (d j)) i j w)‖^2 :=
    Finset.single_le_sum (f := fun w : RWord d i => ‖ψ.amp (joinAt (D := fun j => Fin (d j)) i j w)‖^2) (fun z _ => sq_nonneg _) (Finset.mem_univ z)
  rw [← gram_diag_eq_sliceMass ψ i p hp j,hj] at H
  by_contra h
  exact (not_lt_of_ge H) (pow_pos (norm_pos_iff.mpr h) _)

private theorem reassemble_apart (i : Fin n) (z : Word d) :
    joinAt (D := fun j => Fin (d j)) i (z i) (fun j : Apart i => z j.val) = z := by
  funext j
  by_cases h : j = i
  · rw [h,joinAt_self]
  · exact joinAt_other (D := fun j => Fin (d j)) i (z i) (fun j : Apart i => z j.val) ⟨j,h⟩

theorem two_positive_schmidt_of_genuine (ψ : PureState d) (hψ : Genuine ψ) (hn : 2 ≤ n)
    (i : Fin n) (p : Fin (d i) → ℝ)
    (hp : ∀ k l, onePartyGram ψ i k l = if k = l then (p k : ℂ) else 0)
    (h₀ : ∀ j, 0 ≤ p j) :
    ∃ a b : Fin (d i), a ≠ b ∧ 0 < p a ∧ 0 < p b := by
  classical
  obtain ⟨z,hz⟩ : ∃ z, ψ.amp z ≠ 0 := by
    by_contra! H
    have h := ψ.norm_one
    simp [H] at h
  let a := z i
  have ha : 0 < p a := by
    by_contra! hh
    have H := gram_diag_null_slice ψ i p hp a (le_antisymm hh (h₀ a)) (fun j : Apart i => z j.val)
    rw [show a = z i from rfl, reassemble_apart] at H
    exact hz H
  by_contra! hf
  have hzero (b : Fin (d i)) (hb : b ≠ a) : p b = 0 :=
    le_antisymm (hf a b hb.symm ha) (h₀ b)
  let S : Finset (Fin n) := {i}
  have hSproper : S ≠ Finset.univ := by
    intro H
    have Hn := congrArg Finset.card H
    have Hbad : 1 = n := by simpa [S] using Hn
    omega
  apply hψ S (Finset.singleton_nonempty i) hSproper
  let f (w : (j : S) → Fin (d j.val)) : ℂ := if w ⟨i,Finset.mem_singleton_self i⟩ = a then 1 else 0
  let g (w : (j : (Sᶜ : Finset (Fin n))) → Fin (d j.val)) : ℂ :=
    ψ.amp (joinAt (D := fun j => Fin (d j)) i a
      (fun j : Apart i => w ⟨j.val,Finset.mem_compl.mpr (fun H => j.property (Finset.mem_singleton.mp H))⟩))
  refine ⟨f,g,fun x => ?_⟩
  change ψ.amp x = (if x i = a then 1 else 0) *
    ψ.amp (joinAt (D := fun j => Fin (d j)) i a (fun j : Apart i => x j.val))
  by_cases hx : x i = a
  · rw [if_pos hx,one_mul,← hx,reassemble_apart]
  · rw [if_neg hx,zero_mul]
    have H := gram_diag_null_slice ψ i p hp (x i) (hzero _ hx) (fun j : Apart i => x j.val)
    rwa [reassemble_apart] at H

end SingleCopyGisin
#print axioms SingleCopyGisin.two_positive_schmidt_of_genuine
