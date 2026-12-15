module

public import RankNormalize
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

open scoped BigOperators
namespace SingleCopyGisin

def lastApart (m : ℕ) : Fin m ≃ Apart (Fin.last m) where
  toFun i := ⟨i.castSucc, by
    intro e
    have h := congrArg Fin.val e
    exact (Nat.ne_of_lt i.isLt) h⟩
  invFun i := ⟨i.val.val, by
    have hne : i.val.val ≠ m := fun e => i.property (Fin.ext e)
    have hm := i.val.isLt
    omega⟩
  left_inv i := by ext; rfl
  right_inv i := by apply Subtype.ext; ext; rfl

theorem last_rankContract {m : ℕ}
    (ψ : PureState (fun _ : Fin (m+1) => 2))
    (x : Fin 2 → ℂ) (y : Fin m → Fin 2) :
    rankContract ψ (Fin.last m) x (restWordEquiv (lastApart m) (fun _ => 2) y) =
      ∑ k, x k * ψ.amp (Fin.snoc y k) := by
  apply Finset.sum_congr rfl
  intro k _
  congr 2
  funext j
  refine Fin.lastCases ?_ ?_ j
  · rw [joinAt_self,Fin.snoc_last]
  · intro j
    rw [Fin.snoc_castSucc]
    change joinAt (D := fun _ : Fin (m+1) => Fin 2) (Fin.last m) k (restWordEquiv (lastApart m) (fun _ => 2) y) (lastApart m j).val = _
    rw [joinAt_other]
    simp [restWordEquiv]

noncomputable def tailBraContract {m r : ℕ}
    (ψ : PureState (fun _ : Fin (m+r) => 2))
    (v : Fin r → Fin 2 → ℂ) (z : Fin m → Fin 2) : ℂ :=
  ∑ w : Fin r → Fin 2, (∏ i, v i (w i)) * ψ.amp (Fin.append z w)

theorem tailBraContract_snoc {m r : ℕ}
    (ψ : PureState (fun _ : Fin (m+r+1) => 2))
    (x : Fin 2 → ℂ) (v : Fin r → Fin 2 → ℂ) (z : Fin m → Fin 2) :
    tailBraContract (m := m) (r := r+1) ψ (Fin.snoc v x) z =
      ∑ w : Fin r → Fin 2, (∏ i, v i (w i)) *
        rankContract ψ (Fin.last (m+r)) x
          (restWordEquiv (lastApart (m+r)) _ (Fin.append z w)) := by
  classical
  unfold tailBraContract
  rw [← (Fin.snocEquiv (fun _ : Fin (r+1) => Fin 2)).sum_comp]
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  rw [last_rankContract,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  change _ * ψ.amp (Fin.append (m := m) (n := r+1) z (Fin.snoc w k)) = _
  rw [Fin.append_snoc,Fin.prod_univ_castSucc]
  simp only [Fin.snocEquiv,Equiv.coe_fn_mk,Fin.snoc_castSucc,Fin.snoc_last]
  ring

theorem choose_tail_bras_in_product_patch {m r : ℕ} (hm : 2 ≤ m)
    (ψ : PureState (fun _ : Fin (m+r) => 2)) (hψ : Genuine ψ)
    (U : Fin r → Set (Fin 2 → ℂ)) (hU : ∀ i, IsOpen (U i))
    (hN : ∀ i, (U i).Nonempty) :
    ∃ v : Fin r → Fin 2 → ℂ, (∀ i, v i ∈ U i) ∧
      ∃ φ : PureState (fun _ : Fin m => 2), Genuine φ ∧
        ∃ c : ℂ, c ≠ 0 ∧ ∀ z, tailBraContract ψ v z = c * φ.amp z := by
  classical
  induction r with
  | zero =>
    refine ⟨Fin.elim0,(fun j => j.elim0),ψ,hψ,1,one_ne_zero,?_⟩
    intro z
    simp [tailBraContract]
    congr 1
    funext j
    exact Fin.append_left _ _ j
  | succ r ih =>
    let i := Fin.last (m+r)
    let e := lastApart (m+r)
    let O := U (Fin.last r)
    obtain ⟨x₀,hx₀⟩ := hN (Fin.last r)
    obtain ⟨x,hx,hxU⟩ := exists_genuine_contraction_in_eventually ψ hψ i x₀
      ((hU (Fin.last r)).mem_nhds hx₀)
    have hnz := rankContract_nonzero_of_genuine ψ i e (by omega : 2 ≤ m+r) hx
    have hp := contractionWeight_pos ψ i x hnz
    let χ : PureState (fun _ : Fin (m+r) => 2) := normalizedContraction ψ i e x hp
    have hχ : Genuine χ := normalizedContraction_genuine ψ i e x hp hx
    obtain ⟨u,hu,φ,hφ,c,hc,he⟩ := ih χ hχ (fun j => U j.castSucc)
      (fun j => hU j.castSucc) (fun j => hN j.castSucc)
    let w : Fin (r+1) → Fin 2 → ℂ := Fin.snoc u x
    let N : ℂ := Real.sqrt (contractionWeight ψ i x)
    have hNzero : N ≠ 0 := by
      dsimp only [N]
      exact_mod_cast (Real.sqrt_pos.mpr hp).ne'
    refine ⟨w,?_,φ,hφ,N*c,mul_ne_zero hNzero hc,?_⟩
    · intro j
      induction j using Fin.lastCases with
      | last => simpa [w] using! hxU
      | cast j => simpa [w] using hu j
    · intro z
      rw [show w = Fin.snoc u x from rfl,tailBraContract_snoc]
      have hraw (y : Fin (m+r) → Fin 2) :
          rankContract ψ (Fin.last (m+r)) x
            (restWordEquiv (lastApart (m+r)) _ y) = N * χ.amp y := by
        have hchi : χ.amp y =
            rankContract ψ (Fin.last (m+r)) x (restWordEquiv (lastApart (m+r)) _ y) / N := rfl
        rw [hchi, ← mul_div_assoc, mul_comm N, mul_div_cancel_right₀ _ hNzero]
      calc
        _ = ∑ y : Fin r → Fin 2, N * ((∏ j, u j (y j)) * χ.amp (Fin.append z y)) := by
          apply Finset.sum_congr rfl
          intro y _
          calc
            _ = (∏ i, u i (y i)) * (N * χ.amp (Fin.append z y)) :=
              congrArg (fun A : ℂ => (∏ i, u i (y i)) * A) (hraw (Fin.append z y))
            _ = _ := by ring
        _ = N * tailBraContract χ u z := by rw [tailBraContract, Finset.mul_sum]
        _ = _ := by rw [he,mul_assoc]

#print axioms choose_tail_bras_in_product_patch
end SingleCopyGisin
