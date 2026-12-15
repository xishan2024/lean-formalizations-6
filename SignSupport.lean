module

public import Aligned

@[expose] public section

open scoped BigOperators
namespace SingleCopyGisin
theorem mismatch_word_zero {n : ℕ} (f : (Fin n → Fin 2) → ℂ) (i j : Fin n)
    (h : (∑ z, if z i ≠ z j then ‖f z‖^2 else 0) = 0)
    (z : Fin n → Fin 2) (hz : z i ≠ z j) : f z = 0 := by
  classical
  have hh : (if z i ≠ z j then ‖f z‖^2 else 0) ≤
      ∑ w, if w i ≠ w j then ‖f w‖^2 else 0 :=
    Finset.single_le_sum
      (f := fun w : Fin n → Fin 2 => if w i ≠ w j then ‖f w‖^2 else 0)
      (fun w _ => by split <;> positivity) (Finset.mem_univ z)
  rw [if_pos hz,h] at hh
  by_contra hn
  exact (not_le_of_gt (pow_pos (norm_pos_iff.mpr hn) _)) hh

theorem coordinate_sign_agrees {n : ℕ} (f : (Fin n → Fin 2) → ℂ) (i j : Fin n)
    (h : (∑ z, if z i ≠ z j then ‖f z‖^2 else 0) = 0) (z : Fin n → Fin 2) :
    Aligned.sign (z i) * f z = Aligned.sign (z j) * f z := by
  by_cases hz : z i = z j
  · rw [hz]
  · rw [mismatch_word_zero f i j h z hz, mul_zero,mul_zero]

theorem mismatch_star_two_words {n : ℕ} (f : (Fin n → Fin 2) → ℂ) (i : Fin n)
    (h : ∀ j, j ≠ i → (∑ z, if z i ≠ z j then ‖f z‖^2 else 0) = 0) :
    ∀ z, f z = (if z = (fun _ => 0) then f (fun _ => 0) else 0) +
        (if z = (fun _ => 1) then f (fun _ => 1) else 0) := by
  classical
  intro z
  have hn : (fun _ : Fin n => (0 : Fin 2)) ≠ (fun _ => 1) := by
    intro h
    have he := congrFun h i
    norm_num at he
  by_cases h0 : z = (fun _ => 0)
  · subst z; simp [hn]
  by_cases h1 : z = (fun _ => 1)
  · subst z; simp [hn.symm]
  simp only [h0,h1,if_false,add_zero]
  have hh : ∃ j, z i ≠ z j := by
    by_contra! q
    have he : z = fun _ => z i := funext (fun j => (q j).symm)
    have what : z i = 0 ∨ z i = 1 := by omega
    rcases what with w | w
    · exact h0 (by simpa [w] using he)
    · exact h1 (by simpa [w] using he)
  obtain ⟨j,hj⟩ := hh
  have hji : j ≠ i := by intro he; exact hj (by simp [he])
  exact mismatch_word_zero f i j (h j hji) z hj

#print axioms coordinate_sign_agrees
#print axioms mismatch_star_two_words

end SingleCopyGisin

