module

public import BasisTransfer
public import SignSupport

@[expose] public section

open scoped BigOperators
namespace SingleCopyGisin
open Aligned

section Transport
variable {n : ℕ}

def oneSite (i : Fin n) (M : Mat) (j : Fin n) (a b : Fin 2) : ℂ :=
  if j = i then M a b else if a = b then 1 else 0

theorem act_eq_liftTensor (i : Fin n) (M : Mat) (f : Tensor (Fin n)) (z : Fin n → Fin 2) :
    act i M f z = liftTensor (oneSite i M) f z := by
  classical
  let U (b : Fin 2) := Function.update z i b
  have ui : Function.Injective U := by
    intro a b h
    simpa [U] using congrFun h i
  let S : Finset (Fin n → Fin 2) := Finset.univ.map ⟨U,ui⟩
  let F (y : Fin n → Fin 2) := (∏ j, oneSite i M j (z j) (y j)) * f y
  have hf (b : Fin 2) : F (U b) = M (z i) b * f (U b) := by
    have hp : (∏ j, oneSite i M j (z j) ((U b) j)) = M (z i) b := by
      rw [← Finset.prod_erase_mul _ (fun j => oneSite i M j (z j) ((U b) j))
        (Finset.mem_univ i)]
      have hz (j : Fin n) (hj : j ∈ (Finset.univ : Finset (Fin n)).erase i) :
          oneSite i M j (z j) ((U b) j) = 1 := by
        have hji := (Finset.mem_erase.mp hj).1
        simp [oneSite,U,hji,Function.update_of_ne hji]
      have h1 : (∏ j ∈ (Finset.univ : Finset (Fin n)).erase i,
          oneSite i M j (z j) ((U b) j)) = 1 := Finset.prod_eq_one hz
      rw [h1]
      simp [U,oneSite]
    exact congrArg (· * f (U b)) hp
  have hzero (y : Fin n → Fin 2) (hy : y ∉ S) : F y = 0 := by
    have hh : ∃ j, j ≠ i ∧ z j ≠ y j := by
      by_cases H : ∃ j, j ≠ i ∧ z j ≠ y j
      · exact H
      exfalso
      push_neg at H
      apply hy
      apply Finset.mem_map.mpr
      refine ⟨y i, Finset.mem_univ _, ?_⟩
      change U (y i) = y
      funext j
      by_cases hi : j = i
      · subst j; simp [U]
      · simp [U,Function.update_of_ne hi,H j hi]
    obtain ⟨j,hji,hzy⟩ := hh
    have h0 : oneSite i M j (z j) (y j) = 0 := by simp [oneSite,hji,hzy]
    unfold F
    rw [Finset.prod_eq_zero (Finset.mem_univ j) h0,zero_mul]
  calc
    _ = ∑ b, F (U b) := by unfold act; simp_rw [hf]; rfl
    _ = ∑ y ∈ S, F y := by rw [Finset.sum_map]; rfl
    _ = _ := by
      exact Finset.sum_subset (Finset.subset_univ S) (fun y _ hy => hzero y hy)

theorem act_liftTensor_intertwine (V : Fin n → Mat) (i : Fin n)
    (M N : Mat) (f : Tensor (Fin n))
    (hMN : mul M (V i) = mul (V i) N) :
    act i M (liftTensor V f) = liftTensor V (act i N f) := by
  funext z
  rw [act_eq_liftTensor, liftTensor_comp]
  have he : act i N f = liftTensor (oneSite i N) f := funext (act_eq_liftTensor i N f)
  rw [he,liftTensor_comp]
  congr 1
  funext j a b
  by_cases hj : j = i
  · subst j
    simpa only [oneSite,ite_true,mul] using congrFun (congrFun hMN a) b
  · simp [oneSite,hj,Finset.sum_ite_eq,Finset.sum_ite_eq']

theorem act_basis_sign_intertwine (V : (i : Fin n) → Basis 2) (i : Fin n)
    (f : Tensor (Fin n)) :
    act i (mul (mul (V i).coef diagonal) (fun a b => star ((V i).coef b a)))
      (liftTensor (fun j => (V j).coef) f) =
    liftTensor (fun j => (V j).coef) (act i diagonal f) := by
  apply act_liftTensor_intertwine
  funext a b
  let L := mul (V i).coef diagonal
  change (∑ z, (∑ t, L a t * star ((V i).coef z t)) * (V i).coef z b) = L a b
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ t, L a t * (∑ z, star ((V i).coef z t) * (V i).coef z b) := by
      apply Finset.sum_congr rfl
      intro t _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      ring
    _ = _ := by simp_rw [(V i).inner,mul_ite,mul_one,mul_zero]; simp

theorem original_sign_agrees (V : (i : Fin n) → Basis 2)
    (ψ : PureState (fun _ : Fin n => 2)) (i j : Fin n)
    (h : (∑ z, if z i ≠ z j then ‖(toLocalCoordinates V ψ).amp z‖^2 else 0) = 0) :
    act i (mul (mul (V i).coef diagonal) (fun a b => star ((V i).coef b a))) ψ.amp =
    act j (mul (mul (V j).coef diagonal) (fun a b => star ((V j).coef b a))) ψ.amp := by
  rw [fromLocalCoordinates V ψ,act_basis_sign_intertwine,act_basis_sign_intertwine]
  apply congrArg (liftTensor (fun j => (V j).coef))
  funext z
  rw [act_diagonal, act_diagonal]
  exact coordinate_sign_agrees _ i j h z

#print axioms original_sign_agrees
def adj (M : Mat) : Mat := fun a b => star (M b a)

theorem mul_assoc_matrix (M N P : Mat) :
    mul (mul M N) P = mul M (mul N P) := by
  funext a b
  simp only [mul,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

theorem basis_left_matrix (V : Basis 2) :
    mul (adj V.coef) V.coef = fun a b => if a=b then 1 else 0 := by
  funext a b
  exact V.inner a b

theorem basis_right_matrix (V : Basis 2) :
    mul V.coef (adj V.coef) = fun a b => if a=b then 1 else 0 := by
  funext a b
  exact basis_row_inner V a b

theorem mul_one_matrix (M : Mat) :
    mul M (fun a b => if a=b then 1 else 0) = M := by
  funext a b
  simp [mul,Finset.sum_ite_eq']

theorem one_mul_matrix (M : Mat) :
    mul (fun a b => if a=b then 1 else 0) M = M := by
  funext a b
  simp [mul,Finset.sum_ite_eq]

theorem diagonal_square :
    mul diagonal diagonal = fun a b => if a=b then 1 else 0 := by
  funext a b
  fin_cases a <;> fin_cases b <;> norm_num [mul,Fin.sum_univ_two,diagonal,sign]

noncomputable def signInBasis (V : Basis 2) : Mat := mul (mul V.coef diagonal) (adj V.coef)

theorem signInBasis_square (V : Basis 2) :
    mul (signInBasis V) (signInBasis V) = fun a b => if a=b then 1 else 0 := by
  unfold signInBasis
  rw [← mul_assoc_matrix _ (mul V.coef diagonal),mul_assoc_matrix (mul V.coef diagonal)]
  rw [← mul_assoc_matrix (adj V.coef),basis_left_matrix,one_mul_matrix]
  rw [mul_assoc_matrix V.coef,diagonal_square,mul_one_matrix,basis_right_matrix]

theorem signInBasis_trace (V : Basis 2) :
    signInBasis V 0 0 + signInBasis V 1 1 = 0 := by
  have h (i : Fin 2) : (∑ z, star (V.coef z i) * V.coef z i) = 1 := by
    simpa using V.inner i i
  simp [Fin.sum_univ_two] at h
  simp [signInBasis, mul,Fin.sum_univ_two,adj,diagonal,sign]
  linear_combination h.1 - h.2

#print axioms signInBasis_square
#print axioms signInBasis_trace
end Transport
end SingleCopyGisin

