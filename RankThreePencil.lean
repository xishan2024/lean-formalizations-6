module

public import RankOneFiber
public import RankNormalize
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

open scoped BigOperators
namespace SingleCopyGisin

def threeWord (k a b : Fin 2) : Fin 3 → Fin 2 :=
  Fin.cons a (Fin.cons b (Fin.cons k Fin.elim0))

theorem threeWord_eta (z : Fin 3 → Fin 2) : threeWord (z 2) (z 0) (z 1) = z := by
  funext j
  fin_cases j <;> rfl

def threePencil (ψ : PureState (fun _ : Fin 3 => 2)) (k a b : Fin 2) : ℂ :=
  ψ.amp (threeWord k a b)

theorem genuine_qubit_forbids_fixed_site_factor {n : ℕ}
    (ψ : PureState (fun _ : Fin n => 2)) (hψ : Genuine ψ) (hn : 2 ≤ n) (j : Fin n)
    (f : Fin 2 → ℂ) (g : (Fin n → Fin 2) → ℂ)
    (h : ∀ z, ψ.amp z = f (z j) * g (Function.update z j 0)) : False := by
  classical
  let S : Finset (Fin n) := {j}
  have hS : S ≠ Finset.univ := by
    intro e
    have hc := congrArg Finset.card e
    simp [S] at hc
    omega
  apply hψ S (by simp [S]) hS
  let extend (v : (Sᶜ : Finset (Fin n)) → Fin 2) (i : Fin n) :=
    if hi : i ∈ S then 0 else v ⟨i,Finset.mem_compl.mpr hi⟩
  refine ⟨fun u => f (u ⟨j,by simp [S]⟩),fun v => g (extend v),?_⟩
  intro z
  have he : extend (restrict Sᶜ z) = Function.update z j 0 := by
    funext i
    by_cases hi : i = j
    · subst i; simp [extend,S]
    · simp [extend,S,hi,restrict,Function.update_of_ne hi]
  change ψ.amp z = f (z j) * g (extend (restrict Sᶜ z))
  rw [h,he]

theorem genuine_threePencil_no_factor_center
    (ψ : PureState (fun _ : Fin 3 => 2)) (hψ : Genuine ψ)
    (u : Fin 2 → ℂ) (M : Fin 2 → Fin 2 → ℂ)
    (h : ∀ k a b, threePencil ψ k a b = u k * M a b) : False := by
  apply genuine_qubit_forbids_fixed_site_factor ψ hψ (by decide) (2 : Fin 3)
    u (fun z => M (z 0) (z 1))
  intro z
  have hh := h (z 2) (z 0) (z 1)
  unfold threePencil at hh
  rw [threeWord_eta] at hh
  simpa only [Function.update_of_ne (show (0 : Fin 3) ≠ 2 by decide),
    Function.update_of_ne (show (1 : Fin 3) ≠ 2 by decide)] using hh

theorem genuine_threePencil_no_factor_left
    (ψ : PureState (fun _ : Fin 3 => 2)) (hψ : Genuine ψ)
    (u : Fin 2 → ℂ) (M : Fin 2 → Fin 2 → ℂ)
    (h : ∀ k a b, threePencil ψ k a b = u a * M k b) : False := by
  apply genuine_qubit_forbids_fixed_site_factor ψ hψ (by decide) (0 : Fin 3)
    u (fun z => M (z 2) (z 1))
  intro z
  have hh := h (z 2) (z 0) (z 1)
  unfold threePencil at hh
  rw [threeWord_eta] at hh
  simpa only [Function.update_of_ne (show (2 : Fin 3) ≠ 0 by decide),
    Function.update_of_ne (show (1 : Fin 3) ≠ 0 by decide)] using hh

theorem genuine_threePencil_no_factor_right
    (ψ : PureState (fun _ : Fin 3 => 2)) (hψ : Genuine ψ)
    (u : Fin 2 → ℂ) (M : Fin 2 → Fin 2 → ℂ)
    (h : ∀ k a b, threePencil ψ k a b = M k a * u b) : False := by
  apply genuine_qubit_forbids_fixed_site_factor ψ hψ (by decide) (1 : Fin 3)
    u (fun z => M (z 2) (z 0))
  intro z
  have hh := h (z 2) (z 0) (z 1)
  unfold threePencil at hh
  rw [threeWord_eta] at hh
  simpa only [Function.update_of_ne (show (2 : Fin 3) ≠ 1 by decide),
    Function.update_of_ne (show (0 : Fin 3) ≠ 1 by decide),mul_comm] using hh

def qubitMinor (A : Fin 2 → Fin 2 → ℂ) : ℂ := A 0 0 * A 1 1 - A 0 1 * A 1 0

theorem allMinorsZero_of_qubitMinor_zero (A : Fin 2 → Fin 2 → ℂ)
    (h : qubitMinor A = 0) : AllMinorsZero A := by
  intro i j k l
  unfold qubitMinor at h
  have h₁ : A 0 1 * A 1 0 - A 0 0 * A 1 1 = 0 := by linear_combination -h
  have h₂ : A 1 0 * A 0 1 - A 1 1 * A 0 0 = 0 := by linear_combination -h
  have h₃ : A 1 1 * A 0 0 - A 1 0 * A 0 1 = 0 := by linear_combination h
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    first | exact h | exact h₁ | exact h₂ | exact h₃ | ring

theorem genuine_threePencil_det_nonzero (ψ : PureState (fun _ : Fin 3 => 2))
    (hψ : Genuine ψ) : ∃ x, qubitMinor (contractSlices (threePencil ψ) x) ≠ 0 := by
  by_contra! hn
  rcases contraction_common_factor (threePencil ψ)
    (fun x => allMinorsZero_of_qubitMinor_zero _ (hn x)) with
    ⟨u,M,h⟩ | ⟨v,M,h⟩
  · exact genuine_threePencil_no_factor_left ψ hψ u M h
  · exact genuine_threePencil_no_factor_right ψ hψ v M h

theorem genuine_threePencil_injective (ψ : PureState (fun _ : Fin 3 => 2))
    (hψ : Genuine ψ) :
    Function.Injective (contractSlices (threePencil ψ)) := by
  intro x y h
  let C := threePencil ψ
  have he (a b : Fin 2) :
      (x 0 - y 0) * C 0 a b + (x 1 - y 1) * C 1 a b = 0 := by
    have H := congrFun (congrFun h a) b
    simp only [contractSlices, Fin.sum_univ_two] at H
    change (x 0 - y 0) * threePencil ψ 0 a b +
      (x 1 - y 1) * threePencil ψ 1 a b = 0
    linear_combination H
  have h0 : x 0 = y 0 := by
    by_contra hne
    let t := -(x 1 - y 1) / (x 0 - y 0)
    refine genuine_threePencil_no_factor_center ψ hψ
      (fun k => if k = 0 then t else 1) (C 1) ?_
    intro k a b
    have ht : C 0 a b = t * C 1 a b := by
      dsimp [t]
      rw [div_mul_eq_mul_div, eq_div_iff (sub_ne_zero.mpr hne)]
      linear_combination he a b
    fin_cases k
    · simpa [C] using ht
    · simp [C]
  have h1 : x 1 = y 1 := by
    by_contra hne
    refine genuine_threePencil_no_factor_center ψ hψ
      (fun k => if k = 0 then 1 else 0) (C 0) ?_
    intro k a b
    have ht : C 1 a b = 0 := by
      have H := he a b
      simp [h0] at H
      exact H.resolve_left (sub_ne_zero.mpr hne)
    fin_cases k
    · simp [C]
    · simpa [C] using ht
  funext k
  fin_cases k
  · exact h0
  · exact h1

#print axioms genuine_threePencil_det_nonzero
#print axioms genuine_threePencil_injective
end SingleCopyGisin
