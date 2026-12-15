module

public import ActualSimpleRoot
public import ActualPencilOpen

@[expose] public section

namespace SingleCopyGisin.PairPencil
open Matrix
open scoped Matrix BigOperators

theorem exists_nonsingular_leading_change (K : Fin 2 → Fin 2 → Fin 2 → ℂ)
    (hx : Function.Injective (pencilContract K)) (he : ∃ u, minor2 (pencilContract K u) ≠ 0) :
    ∃ P : Mat2, minor2 P ≠ 0 ∧ minor2 (changePencil K P 1) ≠ 0 ∧
      ∀ t : ℂ, (fun i j => changePencil K P 0 i j+t*changePencil K P 1 i j) ≠ 0 := by
  obtain ⟨u,hu⟩ := he
  have hnon : u ≠ 0 := by
    intro e
    simp [e,pencilContract,minor2] at hu
  let v (j : Fin 2) : ℂ := if u 1 = 0 then (if j=0 then 0 else 1) else (if j=0 then 1 else 0)
  let P : Mat2 := fun i j => if j=0 then v i else u i
  have hd : minor2 P ≠ 0 := by
    by_cases h : u 1=0
    · have h0 : u 0 ≠ 0 := by
        intro h0
        apply hnon
        funext i
        fin_cases i
        · exact h0
        · exact h
      simpa [P,v,minor2,h] using h0
    · simpa [P,v,minor2,h] using h
  have H1 : changePencil K P 1 = pencilContract K u := by
    funext i j
    simp [changePencil,pencilContract,P]
  refine ⟨P,hd,H1 ▸ hu,?_⟩
  intro t hz
  apply hnon
  have E : (fun i j => changePencil K P 0 i j+t*changePencil K P 1 i j) =
    pencilContract K (fun z => v z+t*u z) := by
    funext i j
    simp [changePencil,pencilContract,P,Fin.sum_univ_two]
    ring
  have HZ : pencilContract K (0 : Fin 2 → ℂ) = 0 := by
    funext i j
    simp [pencilContract]
  rw [E,← HZ] at hz
  have H := hx hz
  have h0 : v 0 + t*u 0 = 0 := congrFun H 0
  have h1 : v 1 + t*u 1 = 0 := congrFun H 1
  by_cases hh : u 1=0
  · simp [v,hh] at h1
  · have ht : t = 0 := (mul_eq_zero.mp (by simpa [v,hh] using h1)).resolve_right hh
    simp [v,hh,ht] at h0

theorem minor_change_mul (A B : Mat2) : minor2 (A*B)=minor2 A*minor2 B := by
  simp [minor2,Matrix.mul_apply,Fin.sum_univ_two]
  ring

theorem originalBothSing_iff_changed (K : Fin 2 → Fin 2 → Fin 2 → ℂ) (P : Mat2)
    (hP : minor2 P ≠ 0) :
    (¬ Function.Injective (reducedB (changePencil K P)) ∧
      ¬ Function.Injective (reducedB (swapOutput (changePencil K P)))) ↔
    (¬ Function.Injective (reducedB K) ∧ ¬ Function.Injective (reducedB (swapOutput K))) := by
  simp only [←swapOutput_changePencil, ←hermitianInjective_reduce_iff,hermitianInjective_changePencil _ _ hP]

end SingleCopyGisin.PairPencil
#print axioms SingleCopyGisin.PairPencil.exists_nonsingular_leading_change
