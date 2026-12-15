module

public import SvetlichnyUniform

@[expose] public section

namespace SingleCopyGisin.Svetlichny
open scoped BigOperators
noncomputable section

abbrev qubits (k : ℕ) := fun _ : Fin k => 2

namespace Blocks
variable {k : ℕ} {B : Fin (3*k) → Type}

abbrev grouped (B : Fin (3*k) → Type) (i : Fin 3) :=
  (j : Fin k) → B (finProdFinEquiv (i,j))

def pack (B : Fin (3*k) → Type) : Config B ≃ Config (grouped B) :=
  (Equiv.piCongrLeft B finProdFinEquiv).symm.trans
    { toFun := fun a i j => a (i,j)
      invFun := fun b p => b p.1 p.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

def digits (k : ℕ) : Word (qubits k) ≃ Fin (2^k) :=
  Fintype.equivOfCardEq (by simp [Word,qubits])

def index (k : ℕ) : Word (qubits (3*k)) ≃ Word (triple (2^k)) :=
  (pack (fun _ : Fin (3*k) => Fin 2)).trans (Equiv.piCongrRight fun _ => digits k)

def split (V : Encoder (triple (2^k))) : Encoder (qubits (3*k)) where
  row z := V.row (index k z)
  complete i j := by
    rw [(index k).sum_comp (fun z => star (V.row z i) * V.row z j)]
    exact V.complete i j

variable [∀ i, Fintype (B i)] (M : ∀ i, Frame (Fin 2) (B i))

def block (i : Fin 3) : Frame (Fin (2^k)) (grouped B i) where
  row b z := ∏ j, (M (finProdFinEquiv (i,j))).row (b j) ((digits k).symm z j)
  complete z w := by
    have h := (productFrame (d := qubits k) (C := fun j => B (finProdFinEquiv (i,j)))
      (fun j => M (finProdFinEquiv (i,j)))).complete ((digits k).symm z) ((digits k).symm w)
    simpa only [productFrame,(digits k).symm.injective.eq_iff] using h

theorem product (b : Config B) (z : Word (qubits (3*k))) :
    (productFrame (d := triple (2^k)) (block M)).row (pack B b) (index k z) =
      (productFrame (d := qubits (3*k)) M).row b z := by
  change (∏ i, ∏ j, (M (finProdFinEquiv (i,j))).row (b (finProdFinEquiv (i,j)))
    ((digits k).symm (digits k (fun l => z (finProdFinEquiv (i,l)))) j)) = ∏ i, (M i).row (b i) (z i)
  simp only [Equiv.symm_apply_apply]
  rw [← finProdFinEquiv.prod_comp (fun i => (M i).row (b i) (z i)),Fintype.prod_prod_type]

theorem row (V : Encoder (triple (2^k))) (b : Config B) :
    (compress (split V) (productFrame (d := qubits (3*k)) M)).row b =
    (compress V (productFrame (block M))).row (pack B b) := by
  funext a
  change (∑ z, (productFrame (d := qubits (3*k)) M).row b z * V.row (index k z) a) =
    ∑ z, (productFrame (block M)).row (pack B b) z * V.row z a
  rw [← (index k).sum_comp (fun z => (productFrame (block M)).row (pack B b) z * V.row z a)]
  simp only [product]

end Blocks

namespace Tests
open Blocks
variable {R : Type} [Fintype R] {S : R → Vec → Prop} {w : R → ℝ}
variable {m k : ℕ} {L ε : ℝ} {F : Tests S}

theorem Accurate.split {V : Encoder (triple (2^k))} (h : F.Accurate w V ε) :
    F.Accurate w (Blocks.split V) ε := by
  intro B _ M i
  have he := h (grouped B) (block M) i
  unfold average at he ⊢
  rw [← (pack B).sum_comp] at he
  simpa only [transposeBloch,mass,direction,row] using! he

theorem all_qubits (F : Tests S) (C : Tiling w S m) (hw : ∀ i, 0 < w i) (hr : F.Regular L)
    (h : ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, 1 ≤ k ∧ ∃ V : Encoder (triple (2^k)), F.Accurate w V ε) :
    ∃ (k : ℕ) (_ : 1 ≤ k) (W : Encoder (qubits (3*k))),
      Genuine (encoded W) ∧ POVMLocal W ∧ FrameLocal W := by
  obtain ⟨ε,hε,he⟩ := F.genuine C hw hr
  obtain ⟨k,hk,V,hv⟩ := h ε hε
  obtain ⟨W,hW⟩ := he (d := qubits (3*k)) (fun _ => le_rfl) _ hv.split
  exact ⟨k,hk,W,hW⟩

end Tests
end
end SingleCopyGisin.Svetlichny
