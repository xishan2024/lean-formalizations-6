module

public import SvetlichnyLipschitz

@[expose] public section

namespace SingleCopyGisin.Svetlichny
open scoped BigOperators
noncomputable section

variable {R B : Type} [Fintype R] [Fintype B] {S : R → Vec → Prop}
variable {n m : ℕ} {d : Fin n → ℕ} {w : R → ℝ} {L : ℝ}

theorem compress_gap (V W : Encoder d) (M : Frame (Word d) B) :
    ∑ b, gap ((compress V M).row b) ((compress W M).row b) =
      ∑ z, gap (V.row z) (W.row z) := by
  unfold gap
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  have h := rankLeafAmplitude_parseval M.row (fun z => V.row z j - W.row z j) M.complete
  simpa only [compress,rankLeafAmplitude,mul_sub,Finset.sum_sub_distrib] using h

namespace Tests

variable (F : Tests S)

theorem uniform (hr : F.Regular L) (V W : Encoder d) (M : Frame (Word d) B) (i : R) :
    (F.average (transposeBloch (compress V M)) i -
      F.average (transposeBloch (compress W M)) i)^2 ≤
        4*L*∑ z, gap (V.row z) (W.row z) := by
  rw [← compress_gap V W M]
  exact F.difference hr _ _ i

theorem neighborhood (hr : F.Regular L) (V : Encoder d) {ε : ℝ} (hε : 0 < ε)
    (h : F.Accurate w V (ε/2)) :
    ∃ U : Set (Word d → Fin 2 → ℂ), IsOpen U ∧ V.row ∈ U ∧
      ∀ W : Encoder d, W.row ∈ U → F.Accurate w W ε := by
  let u := fun W : Word d → Fin 2 → ℂ => 4*L*∑ z, gap (W z) (V.row z)
  have hc : Continuous u := by unfold u gap; fun_prop
  refine ⟨{W | u W < (ε/2)^2},isOpen_lt hc continuous_const,?_,?_⟩
  · change u V.row < (ε/2)^2
    simpa [u,gap] using (show (0:ℝ) < (ε/2)^2 by positivity)
  intro W hw B _ M i
  have he := (F.uniform hr W V (productFrame M) i).trans_lt hw
  have h' := (sq_lt_sq₀ (abs_nonneg _) (show 0 ≤ ε/2 by positivity)).mp
    ((sq_abs _).trans_lt he)
  exact lt_of_le_of_lt (abs_sub_le _ _ _) ((add_lt_add h' (h B M i)).trans_eq (add_halves ε))

theorem genuine (C : Tiling w S m) (hw : ∀ i, 0 < w i) (hr : F.Regular L) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {n : ℕ} {d : Fin n → ℕ}, (∀ i, 2 ≤ d i) →
      ∀ V : Encoder d, F.Accurate w V ε →
        ∃ W : Encoder d, Genuine (encoded W) ∧ POVMLocal W ∧ FrameLocal W := by
  obtain ⟨ε,hε,he⟩ := F.sufficient C hw
  refine ⟨ε/2,by positivity,?_⟩
  intro n d hd V hv
  obtain ⟨U,hU,hV,h⟩ := F.neighborhood hr V hε hv
  exact genuine_local_of_open_matching hd U hU V hV (fun W hW => he W (h W hW))

theorem four (C : Tiling w S m) (hw : ∀ i, 0 < w i) (hr : F.Regular L)
    (h : ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, 2 ≤ k ∧ ∃ V : Encoder (triple k), F.Accurate w V ε) :
    ∃ (k : ℕ) (_ : 2 ≤ k) (W : Encoder (triple k)),
      Genuine (encoded W) ∧ POVMLocal W ∧ FrameLocal W := by
  obtain ⟨ε,hε,he⟩ := F.genuine C hw hr
  obtain ⟨k,hk,V,hv⟩ := h ε hε
  obtain ⟨W,hW⟩ := he (d := triple k) (fun _ => hk) V hv
  exact ⟨k,hk,W,hW⟩

end Tests
end
end SingleCopyGisin.Svetlichny
