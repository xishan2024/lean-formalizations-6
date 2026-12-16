module

public import PrivateFourPartyCoupling
public import PrivateFourPartyCapWindows
public import SvetlichnyReduction

@[expose] public section

namespace SingleCopyGisin.Svetlichny.PrivateFourParty
open scoped BigOperators
open Sphere
noncomputable section
variable {X Y A B I : Type} [Fintype A] [Fintype B] [Fintype I]

/-- The corrected caps now imply locality of the *actual* compressed
ensemble law via the new protocol, including zero-weight outcomes. -/
theorem momentCouplings_local [Fintype Y] (M : X → Ensemble A) (N : Y → Ensemble B)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1)
    (z : I → Sphere) (m : I → Vec) (D : ∀ i, AdjacentDisks (z i))
    (r K : ℝ) (hr : 0 ≤ r) (hK : 0 < K)
    (hDisk : ∀ i d, 1 ≤ K*diskWeight w z D i d)
    (hsmall : (7+8*K)*(24*r) ≤ 1/128)
    (h : ∀ y, Nonempty (MomentCoupling w m (N y)
      (fun i v => distSq (z i).val v ≤ r^2))) (x₀ : X) (y₀ : Y) :
    Local (law M N) := by
  classical
  let C := fun y => (h y).some
  let Q : I → Response Y B := fun i => ⟨fun y b => (C y).K.prob i b,
    fun y b => (C y).K.nonneg i b,fun y => (C y).K.total i⟩
  let v : I → Y → B → Sphere := fun i y b =>
    if (Q i).prob y b = 0 then z i else ⟨(N y).t b,(N y).unit b⟩
  have hv (i : I) (y : Y) (b : B) : square (z i) (v i y b) ≤ r^2 := by
    by_cases h0 : (Q i).prob y b = 0
    · simp [v,h0,Sphere.refl,sq_nonneg]
    · have h0' : (C y).K.prob i b ≠ 0 := h0
      simpa [v,h0,square] using (C y).support i b h0'
  have hm (i : I) (y : Y) : capMean (Q i) (fun y b => (v i y b).val) y = m i := by
    funext j
    change ∑ b, (Q i).prob y b * (v i y b).val j = _
    calc
      _ = ∑ b, (Q i).prob y b * (N y).t b j := by
        apply Finset.sum_congr rfl
        intro b _
        by_cases h0 : (Q i).prob y b = 0 <;> simp [v,h0]
      _ = _ := (C y).mean_eq i j
  let W := fun i => SignedWindow.around (z i).val r
  have hLoc := cap_network_locality M w hw hw₁ z m W D Q v hm
    (fun i => SignedWindow.around_covers_center (z i) r hr)
    (fun i y b => SignedWindow.around_covers (z i) (v i y b) r hr (hv i y b)) K (24*r)
    hK (by positivity) hDisk (fun i => SignedWindow.around_width (z i) r) hsmall x₀ y₀
  convert hLoc using 1
  funext x y a b
  symm
  calc
    _ = ∑ i, w i*(Q i).prob y b*((M x).p a*kernel ((M x).t a) ((N y).t b)) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h0 : (Q i).prob y b = 0 <;> simp [v,h0]
    _ = _ := by
      rw [← Finset.sum_mul,(C y).sends]
      unfold law
      ring

variable {n : ℕ} {d : Fin n → ℕ}

def HasCommonCaps (V : Encoder d) (w : I → ℝ) (z : I → Sphere) (m : I → Vec)
    (r : ℝ) : Prop :=
  ∀ (B : Fin n → Type) [∀ i, Fintype (B i)] (N : ∀ i, Frame (Fin (d i)) (B i)),
    Nonempty (MomentCoupling w m (transposeBloch (compress V (productFrame N)))
      (fun i v => distSq (z i).val v ≤ r^2))

theorem HasCommonCaps.frame {V : Encoder d} {w : I → ℝ} {z : I → Sphere} {m : I → Vec}
    {r : ℝ} (h : HasCommonCaps V w z m r) (D : ∀ i, AdjacentDisks (z i))
    (hw : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1) (hr : 0 ≤ r)
    (K : ℝ) (hK : 0 < K) (hDisk : ∀ i d, 1 ≤ K*diskWeight w z D i d)
    (hsmall : (7+8*K)*(24*r) ≤ 1/128) :
    FrameLocal V := by
  intro X _ T _ A _ C _ M N
  let B (y : Config T) := compress V (productFrame (fun i => N i (y i)))
  by_cases he : Nonempty (X × Config T)
  · obtain ⟨x,y⟩ := he
    have hl := momentCouplings_local (fun x => bloch (M x)) (fun y => transposeBloch (B y))
      w hw hw₁ z m D r K hr hK hDisk hsmall (fun y => h C (fun i => N i (y i))) x y
    convert hl using 1
    funext s t a b
    exact born_bloch (M s) (B t) a b
  · exact local_of_empty _ ⟨fun x => mass (M x),fun x => mass_nonneg _,fun x => mass_total _⟩
      ⟨fun y => mass (B y),fun y => mass_nonneg _,fun y => mass_total _⟩ he

end
end SingleCopyGisin.Svetlichny.PrivateFourParty
