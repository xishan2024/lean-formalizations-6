module

public import SvetlichnyDensity
public import SvetlichnyPOVM
public import SvetlichnyTransport

@[expose] public section

namespace SingleCopyGisin.Svetlichny

open scoped BigOperators
noncomputable section

variable {X Y A B : Type} [Fintype A] [Fintype B] {n : ℕ} {d : Fin n → ℕ}

def HasLayers (M : X → Ensemble A) (N : Y → Ensemble B) : Prop := by
  classical
  exact ∃ (u l i : ℕ) (T : Transport N (Fin u)) (z : Fin u → Vec)
    (E : Fin l → Layer X Y A (Fin u)) (H : Fin i → Correction X Y A (Fin u)),
    (∀ x y a b, T.lifted M x y a b - density M T.mass z x a b -
      ∑ k, ((E k).value x y a b - (E k).base x a b) =
        ∑ k, (H k).f x a * (H k).g y b) ∧
    (∀ x a b, ∑ k, (H k).reserve x a b ≤ remainder M T.mass z E x a b)

theorem HasLayers.locality {M : X → Ensemble A} {N : Y → Ensemble B}
    (h : HasLayers M N) (x : X) (y : Y) : Local (law M N) := by
  classical
  obtain ⟨_,_,_,T,z,E,H,hd,hb⟩ := h
  exact local_of_layers M T z E H x y hd hb

theorem local_of_empty (P : Table X Y A B) (f : Response X A) (g : Response Y B)
    (h : ¬ Nonempty (X × Y)) : Local P := by
  exact local_of_sum (L := Unit) (fun _ => 1) (fun _ => zero_le_one) (by simp)
    (fun _ => f) (fun _ => g) (fun x y _ _ => (h ⟨(x,y)⟩).elim)

def MeasuredLayers (V : Encoder d) : Prop :=
  ∀ (X : Type) [Fintype X] (T : Fin n → Type) [∀ i, Fintype (T i)]
    (A : Type) [Fintype A] (C : Fin n → Type) [∀ i, Fintype (C i)]
    (M : X → Frame (Fin 2) A) (N : (i : Fin n) → T i → Frame (Fin (d i)) (C i)),
    HasLayers (fun x => bloch (M x)) (fun y : Config T =>
      transposeBloch (compress V (productFrame (fun i => N i (y i)))))

theorem MeasuredLayers.frame {V : Encoder d} (h : MeasuredLayers V) : FrameLocal V := by
  intro X _ T _ A _ C _ M N
  let B (y : Config T) := compress V (productFrame (fun i => N i (y i)))
  by_cases he : Nonempty (X × Config T)
  · obtain ⟨x,y⟩ := he
    have hl := (h X T A C M N).locality x y
    convert hl using 1
    funext s t a b
    exact born_bloch (M s) (B t) a b
  · exact local_of_empty _ ⟨fun x => mass (M x),fun x => mass_nonneg _,fun x => mass_total _⟩
      ⟨fun y => mass (B y),fun y => mass_nonneg _,fun y => mass_total _⟩ he

theorem genuine_local_of_open_layers (hd : ∀ i, 2 ≤ d i)
    (U : Set (Word d → Fin 2 → ℂ)) (hU : IsOpen U) (V : Encoder d) (hV : V.row ∈ U)
    (h : ∀ W : Encoder d, W.row ∈ U → MeasuredLayers W) :
    ∃ W : Encoder d, Genuine (encoded W) ∧ POVMLocal W ∧ FrameLocal W := by
  obtain ⟨W,hW,hg⟩ := dense_genuine hd U hU V hV
  exact ⟨W,hg,(h W hW).frame.povm,(h W hW).frame⟩

end
end SingleCopyGisin.Svetlichny
