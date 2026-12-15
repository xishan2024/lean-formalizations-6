module

public import FixedFrameInvertible

@[expose] public section

namespace SingleCopyGisin.PairPencil
open Matrix
open scoped BigOperators Matrix

noncomputable def unrotateFactor (U : Mat2) (A : Fin 2 → Fin 2 → ℂ) (j a : Fin 2) : ℂ :=
  ∑ i, star (U i a) * A j i

theorem unrotateFactor_preserves_gram (U : Mat2) (hU : Uᴴ*U=1) (A : Fin 2 → Fin 2 → ℂ)
    (i j : Fin 2) : gram (unrotateFactor U A) i j = gram A i j := by
  have C (p q : Fin 2) : (∑ a, U q a * star (U p a)) = if p=q then 1 else 0 := by
    have hUU : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
    have E := congrArg (fun M : Mat2 => M q p) hUU
    simpa [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,eq_comm] using E
  calc
    _ = ∑ p, ∑ q, (∑ a, U q a * star (U p a)) * (A i p * star (A j q)) := by
      simp only [unrotateFactor,gram,Fin.sum_univ_two,star_add,StarMul.star_mul,star_star]
      ring
    _ = _ := by
      simp_rw [C]
      simp [gram,Fin.sum_univ_two]

theorem rotate_input_commute (K : Fin 2 → Fin 2 → Fin 2 → ℂ) (P U V : Mat2) :
    changePencil (rotateFirst (rotateSecond K V) U) P =
      rotateFirst (rotateSecond (changePencil K P) V) U := by
  funext j a b
  simp only [changePencil,rotateFirst,rotateSecond,Fin.sum_univ_two]
  ring

theorem unrotate_real_product (K : Fin 2 → Fin 2 → Fin 2 → ℂ) (U V : Mat2)
    (hU : Uᴴ*U=1) (hV : Vᴴ*V=1)
    (A B : Fin 2 → Fin 2 → ℂ) (c : Fin 2 → ℂ)
    (h : rotateFirst (rotateSecond K V) U = productColumns (fun j a => c j * A j a) B) :
    K = productColumns (fun j a => c j * unrotateFactor U A j a) (unrotateFactor V B) := by
  have L (T : Mat2) (j a : Fin 2) (H : Tᴴ*T=1) :
      (∑ i, star (T i j)*T i a) = if j=a then 1 else 0 := by
    have E := congrFun (congrFun H j) a
    simpa [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply] using E
  funext j a b
  calc
    K j a b = ∑ i, ∑ k, star (U i a)*star (V k b)*
        rotateFirst (rotateSecond K V) U j i k := by
      symm
      calc
        _ = ∑ p, ∑ q,
          (∑ i, star (U i a)*U i p)*(∑ k, star (V k b)*V k q)*K j p q := by
            simp only [rotateFirst,rotateSecond,Fin.sum_univ_two]
            ring
        _ = _ := by
          simp_rw [L U _ _ hU,L V _ _ hV,ite_mul,one_mul,zero_mul]
          simp [Finset.sum_ite_eq']
    _ = _ := by
      rw [h]
      simp only [productColumns,unrotateFactor,Fin.sum_univ_two]
      ring

end SingleCopyGisin.PairPencil
#print axioms SingleCopyGisin.PairPencil.unrotate_real_product
