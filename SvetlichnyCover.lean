module

public import SvetlichnyMatching

@[expose] public section

namespace SingleCopyGisin.Svetlichny

open scoped BigOperators
noncomputable section

variable {X Y A B U I : Type} [Fintype A] [Fintype B] [Fintype U] [Fintype I]
variable [DecidableEq B] [DecidableEq I] {N : Y → Ensemble B} {T : Transport N U} {y₀ : Y}

theorem bad_near {t z u : Vec} (ht : dot t t = 1) (hz : dot z z = 1) (hu : dot u u = 1)
    (ha : kernel t z < radius^2/2) (hd : distSq z u ≤ (radius/10)^2) :
    kernel t u < (3/32)^2/2 := by
  have hn : 0 ≤ ∑ i, (t i + z i + (z i-u i))^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  simp only [distSq,kernel,dot,Fin.sum_univ_three,radius] at *
  linarith

namespace Matching
variable (C : Matching T y₀ I) (M : X → Ensemble A)

abbrev Sign := Fin 3 × Bool
abbrev Mesh := ∀ i : I, ∀ e : Sign, (C.sector M i e).Grid

variable {C M} (G : C.Mesh M)

abbrev Index := Σ i : I, Σ e : Sign, (G i e).levels

def family (l : Index G) : Layer X Y A U := (G l.1 l.2.1).term l.2.2

open scoped Classical
theorem cell_sum (x : X) (y : Y) (a : A) (u : U) (i : I)
    (h : kernel ((M x).t a) (T.v y₀ u) < (3/32)^2/2) :
    (∑ e : Sign, ∑ b : (G i e).levels, ((G i e).term b).value x y a u) =
      (if C.cell u = i ∧ C.bad M i x a then T.lifted M x y a u else 0) ∧
    (∑ e : Sign, ∑ b : (G i e).levels, ((G i e).term b).base x a u) =
      (if C.cell u = i ∧ C.bad M i x a then T.lifted M x y₀ a u else 0) := by
  classical
  by_cases he : C.cell u = i ∧ C.bad M i x a
  · have hw : C.part i u = T.mass u := by simp [part,he.1]
    have hv (v : Y) : T.lifted M x v a u = ∑ e : Sign,
        (M x).p a * T.mass u * halfSq (project e ((M x).t a) + project e (T.v v u)) := by
      rw [← Finset.mul_sum, projection_sum _ (T.v v u) ((M x).unit a) ((N v).unit _)]
      rfl
    rw [ite_eq_left he,ite_eq_left he,hv y,hv y₀]
    constructor
    · apply Finset.sum_congr rfl
      intro e _
      rw [(G i e).near_value x y a u (C.clear M x a u h i e) he.2]
      simp only [sector,hw,add_assoc,add_sub_cancel]
    · apply Finset.sum_congr rfl
      intro e _
      rw [(G i e).near_base x a u (C.clear M x a u h i e) he.2]
      simp only [sector,hw,add_assoc,add_sub_cancel]
  · have hz (e : Sign) (b : (G i e).levels) :
        ((G i e).term b).value x y a u = 0 ∧ ((G i e).term b).base x a u = 0 := by
      refine (G i e).zero_value x y a u (C.clear M x a u h i e) ?_ b
      by_cases hi : C.cell u = i
      · exact .inl fun ha => he ⟨hi,ha⟩
      · exact .inr (by simp [sector,part,hi])
    rw [ite_eq_right he,ite_eq_right he]
    exact ⟨Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun b _ => (hz e b).1,
      Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun b _ => (hz e b).2⟩

theorem cover (x : X) (y : Y) (a : A) (u : U) (ha : C.bad M (C.cell u) x a) :
    T.lifted M x y a u = ∑ l, (family G l).value x y a u ∧
    T.lifted M x y₀ a u = ∑ l, (family G l).base x a u := by
  classical
  have h := bad_near ((M x).unit a) (C.unit (C.cell u)) ((N y₀).unit (T.label y₀ u))
    ha (C.near y₀ u)
  simp only [Index,family,Fintype.sum_sigma]
  constructor
  · simp_rw [fun i => (cell_sum G x y a u i h).1]
    simp [ite_and,ha]
  · simp_rw [fun i => (cell_sum G x y a u i h).2]
    simp [ite_and,ha]

theorem base_vanish (x : X) (a : A) (u : U)
    (ha : ¬C.bad M (C.cell u) x a) (h : kernel ((M x).t a) (T.v y₀ u) < (3/32)^2/2) :
    ∑ l, (family G l).base x a u = 0 := by
  classical
  simp only [Index,family,Fintype.sum_sigma]
  simp_rw [fun i => (cell_sum G x y₀ a u i h).2]
  simp [ite_and,ha]

end Matching
end
end SingleCopyGisin.Svetlichny
