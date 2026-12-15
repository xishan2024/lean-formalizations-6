module

public import SvetlichnyFour
public import SvetlichnyMargin

@[expose] public section

namespace SingleCopyGisin.Svetlichny
open scoped BigOperators
noncomputable section

variable {X Y A B U I : Type} [Fintype A] [Fintype B] [Fintype U] [Fintype I]
variable [DecidableEq B] [DecidableEq I] {N : Y → Ensemble B} {T : Transport N U} {y₀ : Y}

theorem separated {t z w : Vec} (ht : dot t t = 1) (hz : dot z z = 1) (hw : dot w w = 1)
    (h : kernel t z < radius^2/2) (k : kernel t w < radius^2/2) :
    distSq z w < 4*radius^2 := by
  have hn : 0 ≤ ∑ i, (t i+z i+(t i+w i))^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  simp only [kernel,distSq,dot,Fin.sum_univ_three] at *
  linarith

namespace Matching
variable (C : Matching T y₀ I)

def link (i j : I) := compatible (C.z i) (C.z j)

def Five : Prop := ∀ i j : I, ∃ s : Fin 5 → I,
  (∀ t, C.link i (s t) ∧ C.link (s t) j) ∧
  ∀ t v, t ≠ v → 4*radius^2 ≤ distSq (C.z (s t)) (C.z (s v))

omit [DecidableEq I] in
theorem free_cell (hc : C.Five) (M : X → Ensemble A) (x : X) (i j : I)
    (h : (M x).supp.card ≤ 4) (a₀ : A) (h₀ : 0 < (M x).p a₀) :
    ∃ k, C.link i k ∧ C.link k j ∧
      ∀ a, ¬C.bad (fun x => (M x).compactify a₀) k x a := by
  classical
  obtain ⟨s,hlink,hsep⟩ := hc i j
  by_contra hn
  have he (t : Fin 5) : ∃ a : (M x).supp, C.bad M (s t) x a := by
    by_contra h'
    apply hn
    refine ⟨_,(hlink t).1,(hlink t).2,?_⟩
    intro a ha
    obtain ⟨b,hb,eq⟩ := (M x).compact_range a₀ h₀ ⟨a,rfl⟩
    apply h'
    refine ⟨⟨b,hb⟩,?_⟩
    unfold bad at *
    change kernel ((M x).t b) (C.z (s t)) < radius^2/2
    rw [eq]
    exact ha
  choose f hf using he
  have hinj : Function.Injective f := by
    intro t v htv
    by_contra hn
    have hz := hf t
    rw [htv] at hz
    exact (hsep t v hn).not_gt (separated ((M x).unit _) (C.unit _) (C.unit _) hz (hf v))
  have hle := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_fin,Fintype.card_coe] at hle
  omega

omit [DecidableEq I] in
theorem routes (hc : C.Five) (M : X → Ensemble A) (hm : ∀ x, (M x).supp.card ≤ 4)
    (a₀ : X → A) (h₀ : ∀ x, 0 < (M x).p (a₀ x)) (i₀ : I) :
    ∃ D : Routes (fun x => (M x).compactify (a₀ x)) I,
      D.bad = C.bad (fun x => (M x).compactify (a₀ x)) := by
  classical
  let L := fun x => (M x).compactify (a₀ x)
  have he (i j : I) (x : X) : ∃ k, C.link i k ∧ C.link k j ∧ ∀ a, ¬C.bad L k x a :=
    C.free_cell hc M x i j (hm x) (a₀ x) (h₀ x)
  choose k h1 h2 h3 using he
  let root := fun x => k i₀ i₀ x
  let R := fun i j => shared L _ _ (C.unit i) (C.unit j)
  have hz (i j : I) (h : C.link i j) (x : X) (a : A) (ha : C.bad L i x a ∨ C.bad L j x a) :
      (R i j).prob x a = 0 := by
    by_contra hr
    have hs := shared_support L _ _ (C.unit i) (C.unit j) x a hr
    have hb : radius^2/2 ≤ 1/128 := by norm_num [radius]
    rcases ha with hi|hj
    · exact (hb.trans (safe_lower ((L x).unit a) (C.unit i) (C.unit j) h hs)).not_gt hi
    · have h' : C.link j i := by unfold link compatible; rw [dot_comm]; exact h
      exact (hb.trans (safe_lower ((L x).unit a) (C.unit j) (C.unit i) h' (safe_swap hs))).not_gt hj
  refine ⟨⟨C.bad L,C.link,?_,R,fun i j => shared_bound L _ _ (C.unit i) (C.unit j),hz,
    root,fun i x => k i (root x) x,fun x => h3 i₀ i₀ x,fun i x => h3 i (root x) x,
    fun i x => h1 i (root x) x,fun i x => h2 i (root x) x⟩,rfl⟩
  intro i
  unfold link compatible
  rw [C.unit]
  norm_num

theorem local_of_matching [Fintype X] (hc : C.Five) (M : X → Ensemble A) (x₀ : X) :
    Local (law M N) := by
  classical
  refine four_suffices N ?_ M
  intro F hf
  choose a₀ h₀ using fun x => (F x).exists_pos
  obtain ⟨u,_,_⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show ∑ u, T.mass u ≠ 0 by rw [T.total]; norm_num)
  obtain ⟨D,hD⟩ := C.routes hc F hf a₀ h₀ (C.cell u)
  have h := C.locality _ D hD x₀
  convert h using 1
  funext x y a b
  by_cases ha : 0 < (F x).p a
  · simp [law,Ensemble.compactify,ha]
  · have he := le_antisymm (le_of_not_gt ha) ((F x).nonneg a)
    simp [law,Ensemble.compactify,he]

end Matching
end
end SingleCopyGisin.Svetlichny
