module

public import LocalAction

@[expose] public section

open scoped BigOperators
namespace SingleCopyGisin
open Aligned

theorem faithful_center_of_genuine {n : ℕ}
    (ψ : PureState (fun _ : Fin n => 2)) (hψ : Genuine ψ) (hn : 2 ≤ n) (a : Fin n) :
    Function.Injective (fun M : Mat => act a M ψ.amp) := by
  classical
  by_cases hex : ∃ z w : Fin n → Fin 2,
    ψ.amp (Function.update z a 0)*ψ.amp (Function.update w a 1) -
      ψ.amp (Function.update w a 0)*ψ.amp (Function.update z a 1) ≠ 0
  · obtain ⟨z,w,hdet⟩ := hex
    exact act_injective_of_two_columns a ψ.amp z w hdet
  exfalso
  push_neg at hex
  have hp : ∃ z : Fin n → Fin 2, ψ.amp z ≠ 0 := by
    by_contra! e
    have hh := ψ.norm_one
    simp [e] at hh
  obtain ⟨z,hz⟩ := hp
  let S : Finset (Fin n) := {a}
  have hS : S ≠ Finset.univ := by
    intro he
    have hc := congrArg Finset.card he
    simp [S] at hc
    omega
  apply hψ S (by simp [S]) hS
  let ext (w : (i : (Sᶜ : Finset (Fin n))) → Fin 2) (i : Fin n) : Fin 2 :=
    if hi : i ∈ S then 0 else w ⟨i,Finset.mem_compl.mpr hi⟩
  let A (u : (i : S) → Fin 2) := ψ.amp (Function.update z a (u ⟨a,by simp [S]⟩))
  let B (w : (i : (Sᶜ : Finset (Fin n))) → Fin 2) :=
    ψ.amp (Function.update (ext w) a (z a)) / ψ.amp z
  refine ⟨A,B,?_⟩
  intro y
  change ψ.amp y = ψ.amp (Function.update z a (y a)) *
    (ψ.amp (Function.update (ext (restrict Sᶜ y)) a (z a)) / ψ.amp z)
  have he : Function.update (ext (restrict Sᶜ y)) a (z a) =
      Function.update y a (z a) := by
    funext j
    by_cases hj : j = a
    · subst j; simp
    · have ht : j ∉ S := by simpa [S] using hj
      simp [ext,ht,restrict,Function.update_of_ne hj]
  rw [he]
  have cross (r s : Fin 2) :
      ψ.amp (Function.update z a r)*ψ.amp (Function.update y a s) =
      ψ.amp (Function.update z a s)*ψ.amp (Function.update y a r) := by
    have det := hex z y
    have hr : r = 0 ∨ r = 1 := by omega
    have hs : s = 0 ∨ s = 1 := by omega
    rcases hr with e|e <;> rcases hs with f|f <;> rw [e,f]
    · linear_combination det
    · linear_combination -det
  rw [← mul_div_assoc,eq_div_iff hz]
  simpa only [Function.update_eq_self,mul_comm (ψ.amp y) (ψ.amp z)] using cross (z a) (y a)

#print axioms faithful_center_of_genuine
end SingleCopyGisin

