module

public import PrivateFourPartyCaps
public import PrivateFourPartyRobustness

@[expose] public section

namespace SingleCopyGisin.Svetlichny.PrivateFourParty
open scoped BigOperators
open Sphere
noncomputable section

def overlapHat (z : Sphere) (r : ℝ) (v : Vec) : ℝ :=
  max (1 - distSq z.val v / r) 0

theorem overlapHat_nonneg (z : Sphere) (r : ℝ) (v : Vec) : 0 ≤ overlapHat z r v := le_max_right _ _

theorem overlapHat_bound (z v : Sphere) (r : ℝ) (hr : 0 < r) :
    overlapHat z r v.val ≤ 1 := by
  change max (1 - square z v / r) 0 ≤ 1
  exact max_le (by linarith [div_nonneg (Sphere.nonneg z v) hr.le]) zero_le_one

theorem overlapHat_support (z v : Sphere) (r : ℝ) (hr : 0 < r)
    (h : overlapHat z r v.val ≠ 0) : square z v < r := by
  by_contra! h'
  have hh : 1 ≤ square z v / r := (le_div_iff₀ hr).2 (by simpa)
  apply h
  exact max_eq_right (sub_nonpos.mpr hh)

/-- An edge's overlap bumps consume at most one share of the reserve,
whose total across all neighbors is at most the initial cap weight. -/
def reservedBump {I : Type} [Fintype I] (f : I → Vec → ℝ)
    (z : I → I → Fin 4 → Sphere) (r : I → I → ℝ)
    (i j : I) (k : Fin 4) (v : Vec) : ℝ :=
  min (f i v) (f j v) * overlapHat (z i j k) (r i j) v / (4*(Fintype.card I : ℝ))

theorem reservedBump_symmetric {I : Type} [Fintype I] (f : I → Vec → ℝ)
    (z : I → I → Fin 4 → Sphere) (r : I → I → ℝ)
    (hz : ∀ i j, z i j = z j i) (hr : ∀ i j, r i j = r j i) (i j : I) :
    reservedBump f z r i j = reservedBump f z r j i := by
  funext k v
  unfold reservedBump
  rw [min_comm,hz i j,hr i j]

theorem reservedBump_nonneg {I : Type} [Fintype I] (f : I → Vec → ℝ)
    (z : I → I → Fin 4 → Sphere) (r : I → I → ℝ)
    (v : Vec) (hf : ∀ i, 0 ≤ f i v) (i j : I) (k : Fin 4) :
    0 ≤ reservedBump f z r i j k v := by
  unfold reservedBump
  exact div_nonneg (mul_nonneg (le_min (hf i) (hf j)) (overlapHat_nonneg ..)) (by positivity)

theorem reservedBump_fits {I : Type} [Fintype I] (f : I → Vec → ℝ)
    (z : I → I → Fin 4 → Sphere) (r : I → I → ℝ)
    (v : Sphere) (hf : ∀ i, 0 ≤ f i v.val) (hr : ∀ i j, 0 < r i j) (i : I) :
    ∑ j, ∑ k, reservedBump f z r i j k v.val ≤ f i v.val := by
  have : Nonempty I := ⟨i⟩
  let C := 4 * (Fintype.card I : ℝ)
  have hC : 0 < C := by dsimp [C]; positivity
  have hg (j : I) (k : Fin 4) : reservedBump f z r i j k v.val ≤ f i v.val / C := by
    change min (f i v.val) (f j v.val) * overlapHat (z i j k) (r i j) v.val / C ≤ _
    apply div_le_div_of_nonneg_right _ hC.le
    exact (mul_le_of_le_one_right (le_min (hf i) (hf j)) (overlapHat_bound _ v _ (hr i j))).trans
      (min_le_left _ _)
  calc
    _ ≤ ∑ _j : I, ∑ _k : Fin 4, f i v.val / C := Finset.sum_le_sum fun j _ =>
      Finset.sum_le_sum fun k _ => hg j k
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      field_simp [C,show (Fintype.card I : ℝ) ≠ 0 by positivity]
      ring

/-- A true strict cap overlap supplies a symmetric four-patch reserve scheme
on the entire finite packing graph. For every edge its four lifted anchors
form an invertible matrix. -/
theorem symmetric_broad_cap_anchors {a : ℝ} (P : Packing square a) (ha : 0 < a) :
    ∃ z : P.points → P.points → Fin 4 → Sphere,
      (∀ i j, z i j = z j i) ∧ ∀ i j, edge P i j →
      (∀ k, 0 < (BroadCap.windows P ha).f i (z i j k).val ∧
        0 < (BroadCap.windows P ha).f j (z i j k).val) ∧
      IsUnit (anchorMatrix (z i j)).det := by
  classical
  choose W hW using fun i j => show ∃ v : Fin 4 → Sphere, edge P i j →
      (∀ k, 0 < (BroadCap.windows P ha).f i (v k).val ∧
        0 < (BroadCap.windows P ha).f j (v k).val) ∧ IsUnit (anchorMatrix v).det from by
    by_cases h : edge P i j
    · obtain ⟨v,hv,hi⟩ := BroadCap.overlap_anchors P ha i j h
      exact ⟨v,fun _ => ⟨hv,hi⟩⟩
    · exact ⟨fun _ => i.val,fun hh => False.elim (h hh)⟩
  let E := Fintype.equivFin P.points
  let z := fun i j => if E i ≤ E j then W i j else W j i
  refine ⟨z,?_,?_⟩
  · intro i j
    by_cases h : E i = E j
    · have h' := E.injective h
      subst j
      rfl
    · rcases lt_or_gt_of_ne h with h|h
      · simp [z,h.le,h.not_ge]
      · simp [z,h.le,h.not_ge]
  · intro i j h
    by_cases he : E i ≤ E j
    · simpa [z,he] using hW i j h
    · have hj : edge P j i := by simpa [edge,Sphere.symm j.val i.val] using h
      obtain ⟨hh,hu⟩ := hW j i hj
      simpa [z,he] using (show (∀ k, 0 < (BroadCap.windows P ha).f i (W j i k).val ∧
        0 < (BroadCap.windows P ha).f j (W j i k).val) ∧ IsUnit (anchorMatrix (W j i)).det
        from ⟨fun k => (hh k).symm,hu⟩)

end
end SingleCopyGisin.Svetlichny.PrivateFourParty
