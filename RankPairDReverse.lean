module

public import RankPairDPencil
public import SingularPatchBridge
public import RankSuppression

@[expose] public section

open scoped BigOperators
namespace SingleCopyGisin
open Aligned PairPencil

noncomputable def pairPhysicalBasis {n : ℕ} (i j : Fin n) (V W : Basis 2)
    (k : Fin n) : Basis 2 :=
  if k=i then V else if k=j then W else computationalBasis 2

theorem pairPhysicalBasis_coordinates {n : ℕ} (ψ : PureState (fun _ : Fin n => 2))
    {i j : Fin n} (hij : i ≠ j) (V W : Basis 2) :
    (toLocalCoordinates (pairPhysicalBasis i j V W) ψ).amp =
      act i (adj V.coef) (act j (adj W.coef) ψ.amp) := by
  have e1 (f : Tensor (Fin n)) : act i (adj V.coef) f =
      liftTensor (oneSite i (adj V.coef)) f :=
    funext (act_eq_liftTensor i (adj V.coef) f)
  have e2 : act j (adj W.coef) ψ.amp =
      liftTensor (oneSite j (adj W.coef)) ψ.amp :=
    funext (act_eq_liftTensor j (adj W.coef) ψ.amp)
  rw [e1,e2]
  funext z
  rw [liftTensor_comp]
  change liftTensor (fun k a b => star ((pairPhysicalBasis i j V W k).coef b a)) ψ.amp z = _
  congr 1
  funext k a b
  by_cases ki : k=i
  · subst k
    simp [pairPhysicalBasis,oneSite,hij,adj,Finset.sum_ite_eq']
  by_cases kj : k=j
  · subst k
    simp [pairPhysicalBasis,oneSite,hij.symm,adj,Finset.sum_ite_eq]
  simp [pairPhysicalBasis,oneSite,ki,kj,computationalBasis,HighRank.unitCoord,eq_comm]

theorem tripleFiber_roundtrip {n r : ℕ} (e : Fin (3+r) ≃ Fin n)
    (z : Fin n → Fin 2) :
    tripleFiber e (threeWord (z (e (Fin.castAdd r 2))) (z (e (Fin.castAdd r 0)))
      (z (e (Fin.castAdd r 1)))) (fun l => z (e (Fin.natAdd 3 l))) = z := by
  have he : threeWord (z (e (Fin.castAdd r 2))) (z (e (Fin.castAdd r 0)))
      (z (e (Fin.castAdd r 1))) = fun l => z (e (Fin.castAdd r l)) := threeWord_eta (fun l : Fin 3 => z (e (Fin.castAdd r l)))
  rw [he]
  funext j
  obtain ⟨k,rfl⟩ := e.surjective j
  refine Fin.addCases (m := 3) (n := r) ?_ ?_ k
  · intro l; rw [tripleFiber_front]
  · intro l; rw [tripleFiber_tail]

theorem threeWord_update_retained (k a b t : Fin 2) :
    Function.update (threeWord k a b) (1 : Fin 3) t = threeWord k a t := by
  funext j
  fin_cases j <;> rfl

theorem rotated_pair_frame_on_fiber {n r : ℕ} (e : Fin (3+r) ≃ Fin n)
    (ψ : PureState (fun _ : Fin n => 2)) (V W : Basis 2)
    (k p q : Fin 2) (w : Fin r → Fin 2) :
    act (e (Fin.castAdd r 0)) (adj V.coef)
      (act (e (Fin.castAdd r 1)) (adj W.coef) ψ.amp)
      (tripleFiber e (threeWord k p q) w) =
      pairCoord (fun a => star (V.coef a p)) (fun b => star (W.coef b q))
        (fun a b => ψ.amp (tripleFiber e (threeWord k a b) w)) := by
  simp only [act,tripleFiber_front,tripleFiber_update,threeWord_update_trace,
    threeWord_update_retained, adj, Finset.mul_sum, pairCoord,LinearMap.coe_mk,AddHom.coe_mk]
  rw [
    show threeWord k p q (0 : Fin 3) = p from rfl]
  apply Finset.sum_congr rfl
  intro a _
  rw [show threeWord k a q (1 : Fin 3) = q from rfl]
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem pairD_of_fixed_frames_for_every_triple_slice {n r : ℕ}
    (e : Fin (3+r) ≃ Fin n) (ψ : PureState (fun _ : Fin n => 2))
    (V W : Basis 2)
    (h : ∀ k (w : Fin r → Fin 2) p q, p ≠ q →
      pairCoord (fun a => star (V.coef a p)) (fun b => star (W.coef b q))
        (fun a b => ψ.amp (tripleFiber e (threeWord k a b) w)) = 0) :
    PairD ψ (e (Fin.castAdd r 0)) (e (Fin.castAdd r 1)) := by
  let i := e (Fin.castAdd r (0 : Fin 3))
  let j := e (Fin.castAdd r (1 : Fin 3))
  have hij : i ≠ j := fun hh => (show (0 : Fin 3) ≠ 1 by decide)
    (Fin.castAdd_injective 3 r (e.injective hh))
  refine ⟨pairPhysicalBasis i j V W,?_⟩
  intro z hpq
  rw [pairPhysicalBasis_coordinates ψ hij]
  have hh := rotated_pair_frame_on_fiber e ψ V W (z (e (Fin.castAdd r 2))) (z i) (z j)
    (fun l => z (e (Fin.natAdd 3 l)))
  rw [tripleFiber_roundtrip] at hh
  rw [hh]
  exact h _ _ _ _ hpq

#print axioms pairD_of_fixed_frames_for_every_triple_slice
end SingleCopyGisin
