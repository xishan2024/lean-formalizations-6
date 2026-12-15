module

public import SvetlichnyPartition

@[expose] public section

namespace SingleCopyGisin.Svetlichny
open Filter
noncomputable section

theorem common_encoding :
    ∀ᶠ j : ℕ in atTop, ∃ V : Encoder (triple (2^(j*2))),
      (Genuine (encoded V) ∧ POVMLocal V ∧ FrameLocal V) ∧
      Genuine (encoded (Blocks.split V)) ∧ POVMLocal (Blocks.split V) ∧ FrameLocal (Blocks.split V) := by
  have hd : 0 < displacement := by unfold displacement; positivity
  let a := min (1/10^20) (displacement^2/160)
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨P⟩ := Sphere.packing ha
  let F := Sphere.windows P ha
  obtain ⟨L,hL⟩ := Sphere.regular P ha
  obtain ⟨w,hl,hb,ht,hw⟩ := Rotation.areas F
  have hp : ∀ i, 0 < w i := Sphere.weights_pos P ha hw
  have hs : 160*a ≤ displacement^2 := by
    have h : a ≤ displacement^2/160 := min_le_right _ _
    linarith
  obtain ⟨m,⟨C⟩⟩ := Sphere.tiling P ha (min_le_left _ _) hs ht hw
  obtain ⟨ε,hε,he⟩ := F.sufficient C hp
  have hu := (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2)).eventually
    (Rotation.accurate F hL hb hl (ε/2) (by positivity))
  filter_upwards [hu,eventually_gt_atTop 0] with j h hj
  have ha' : Even ((2:ℕ)^j) := Even.pow_of_ne_zero (by decide) hj.ne'
  specialize h ha'
  rw [← pow_mul] at h
  obtain ⟨U,hU⟩ := h
  have hd' : 2 ≤ 2^(j*2) := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ j*2 by omega)
  obtain ⟨O,ho,hu,h⟩ := F.neighborhood hL U hε hU
  obtain ⟨V,hV,z,hz⟩ := dense_anchor O ho U hu
  have hg := genuine_of_anchor V (fun _ => hd') z hz
  let E := Blocks.index (j*2)
  have hq : Genuine (encoded (Blocks.split V)) := by
    refine genuine_of_anchor _ (fun _ => le_rfl) (E.symm z) ?_
    intro y hy
    change V.row (E (E.symm z)) 0 * V.row (E y) 1 -
      V.row (E (E.symm z)) 1 * V.row (E y) 0 ≠ 0
    rw [E.apply_symm_apply]
    exact hz (E y) (by intro e; exact hy (E.injective (by rw [E.apply_symm_apply,e])))
  have hv := (he V (h V hV)).frame
  have hv' := (he _ (h V hV).split).frame
  exact ⟨V,⟨hg,hv.povm,hv⟩,hq,hv'.povm,hv'⟩

theorem four_party_counterexample :
    ∃ (d : ℕ) (_ : 2 ≤ d) (V : Encoder (triple d)),
      Genuine (encoded V) ∧ POVMLocal V ∧ FrameLocal V := by
  obtain ⟨j,⟨V,hV,_⟩,hj⟩ := (common_encoding.and (eventually_gt_atTop 0)).exists
  exact ⟨_,by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ j*2 by omega),V,hV⟩

theorem qubit_counterexample :
    ∀ᶠ j : ℕ in atTop, ∃ V : Encoder (qubits (3*(j*2))),
      Genuine (encoded V) ∧ POVMLocal V ∧ FrameLocal V := by
  filter_upwards [common_encoding] with j h
  obtain ⟨V,_,hV⟩ := h
  exact ⟨Blocks.split V,hV⟩

end
end SingleCopyGisin.Svetlichny
