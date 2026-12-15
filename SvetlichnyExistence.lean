module

public import SvetlichnyRates

@[expose] public section

namespace SingleCopyGisin.Svetlichny
open scoped BigOperators Topology
open Filter
noncomputable section

def CovarianceDecay : Prop :=
  ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ᶠ a : ℕ in atTop, ∀ [NeZero a],
    CovarianceTail (a^2) (a^3) ((↑(a^2 : ℕ) : ℝ)*r^a)

variable {R : Type} [Fintype R] {S : R → Vec → Prop}
variable {w : R → ℝ} {m : ℕ} {L : ℝ}

namespace Tests

def EncodingDecay (F : Tests S) (w : R → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ᶠ a : ℕ in atTop, ∀ [NeZero a],
    ∃ (A : Type) (_ : Fintype A) (P : Distribution A) (V : A → Encoder (triple (a^2))),
      ∀ s : TripleSample (a^2) (a^3), BoundedSample s → ∀ i : R,
        P.prob (fun b => δ < |empiricalScore (V b) (F.f i) s - w i|) ≤
          ((2:ℕ) : ℝ)*Real.exp (-(c*(↑(a^2 : ℕ) : ℝ)^3))

variable (F : Tests S)

theorem large_dimension (hr : F.Regular L) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (ht : CovarianceDecay) (hv : F.EncodingDecay w) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ a : ℕ in atTop, ∃ V : Encoder (triple (a^2)), F.Accurate w V ε := by
  obtain ⟨r,hr₀,hr₁,ht⟩ := ht
  have he : 0 < ε/4 := by positivity
  obtain ⟨c,hc,hv⟩ := hv _ he
  filter_upwards [eventually_gt_atTop 0,ht,hv,mesh_rate L he,
    sample_rate hr₀ hr₁ hε,entropy_rate (Fintype.card R) hc] with a ha ht hv hm hs hn
  let _ : NeZero a := ⟨ha.ne'⟩
  obtain ⟨A,_,P,V,hV⟩ := hv
  exact F.concentration hr hw ht (pow_pos ha 10) he.le he.le hm P V (by positivity) hV hn hs

theorem four_and_qubits (C : Tiling w S m) (hw : ∀ i, 0 < w i) (hr : F.Regular L)
    (ht : CovarianceDecay) (hv : F.EncodingDecay w) :
    ∀ᶠ j : ℕ in atTop, ∃ (V : Encoder (triple (2^(j*2)))) (W : Encoder (qubits (3*(j*2)))),
      (Genuine (encoded V) ∧ POVMLocal V ∧ FrameLocal V) ∧
        (Genuine (encoded W) ∧ POVMLocal W ∧ FrameLocal W) := by
  have hb (i) : 0 ≤ w i ∧ w i ≤ 1 :=
    ⟨(hw i).le,(Finset.single_le_sum (f := w) (fun i _ => (hw i).le)
      (Finset.mem_univ i)).trans_eq C.sum⟩
  obtain ⟨ε,hε,he⟩ := F.genuine C hw hr
  have hu := (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2)).eventually
    (F.large_dimension hr hb ht hv ε hε)
  filter_upwards [hu,eventually_gt_atTop 0] with j h hj
  rw [← pow_mul] at h
  obtain ⟨U,hU⟩ := h
  have hd : 2 ≤ 2^(j*2) := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ j*2 by omega))
  obtain ⟨V,hV⟩ := he (d := triple (2^(j*2))) (fun _ => hd) U hU
  obtain ⟨W,hW⟩ := he (d := qubits (3*(j*2))) (fun _ => le_rfl) _ hU.split
  exact ⟨V,W,hV,hW⟩

end Tests
end
end SingleCopyGisin.Svetlichny
