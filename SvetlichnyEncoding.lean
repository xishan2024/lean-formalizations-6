module

public import SvetlichnyReduction
public import SvetlichnyCompatible

@[expose] public section

namespace SingleCopyGisin.Svetlichny
noncomputable section

variable {X Y A B : Type} [Fintype A] [Fintype B] {n : ℕ} {d : Fin n → ℕ}

def Matched (N : Y → Ensemble B) : Prop := by
  classical
  exact ∀ y₀ : Y, ∃ (u m : ℕ) (T : Transport N (Fin u)) (C : Matching T y₀ (Fin m)), C.Five

theorem Matched.locality [Fintype X] {N : Y → Ensemble B}
    (h : Matched N) (M : X → Ensemble A) : Local (law M N) := by
  classical
  by_cases hxy : Nonempty (X × Y)
  · obtain ⟨x,y⟩ := hxy
    obtain ⟨_,_,_,C,hc⟩ := h y
    exact C.local_of_matching hc M x
  exact local_of_empty _ ⟨fun x => (M x).p,fun x => (M x).nonneg,fun x => (M x).total⟩
    ⟨fun y => (N y).p,fun y => (N y).nonneg,fun y => (N y).total⟩ hxy

def ProductMatching (V : Encoder d) : Prop :=
  ∀ (T : Fin n → Type) [∀ i, Fintype (T i)]
    (C : Fin n → Type) [∀ i, Fintype (C i)] (N : (i : Fin n) → T i → Frame (Fin (d i)) (C i)),
    Matched (fun y : Config T =>
      transposeBloch (compress V (productFrame (fun i => N i (y i)))))

theorem ProductMatching.frame {V : Encoder d} (h : ProductMatching V) : FrameLocal V := by
  intro X _ T _ A _ C _ M N
  convert (h T C N).locality (fun x => bloch (M x)) using 1
  funext x y a b
  exact born_bloch _ _ _ _

theorem genuine_local_of_open_matching (hd : ∀ i, 2 ≤ d i)
    (U : Set (Word d → Fin 2 → ℂ)) (hU : IsOpen U) (V : Encoder d) (hV : V.row ∈ U)
    (h : ∀ W : Encoder d, W.row ∈ U → ProductMatching W) :
    ∃ W : Encoder d, Genuine (encoded W) ∧ POVMLocal W ∧ FrameLocal W := by
  obtain ⟨W,hW,hg⟩ := dense_genuine hd U hU V hV
  exact ⟨W,hg,(h W hW).frame.povm,(h W hW).frame⟩

abbrev triple (d : ℕ) := fun _ : Fin 3 => d

theorem four_of_open_matching {d : ℕ} (hd : 2 ≤ d)
    (U : Set (Word (triple d) → Fin 2 → ℂ)) (hU : IsOpen U)
    (V : Encoder (triple d)) (hV : V.row ∈ U)
    (h : ∀ W : Encoder (triple d), W.row ∈ U → ProductMatching W) :
    ∃ W : Encoder (triple d), Genuine (encoded W) ∧ POVMLocal W ∧ FrameLocal W :=
  genuine_local_of_open_matching (fun _ => hd) U hU V hV h

end
end SingleCopyGisin.Svetlichny
