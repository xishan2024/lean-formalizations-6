module

public import SvetlichnyStability

@[expose] public section

namespace SingleCopyGisin.Svetlichny
open scoped BigOperators
noncomputable section

variable {X Y A B U I : Type} [Fintype A] [Fintype B] [Fintype U] [Fintype I]
variable [DecidableEq B] [DecidableEq I] {M : X → Ensemble A} {N : Y → Ensemble B}
variable {T : Transport N U} {y₀ : Y}

def radius : ℝ := 1/10^5
def displacement : ℝ := 2/2^400
def sizeBound : ℝ := 10^14

def project (e : Fin 3 × Bool) (v : Vec) := if e.2 then v e.1 else -v e.1

theorem project_bound (e : Fin 3 × Bool) (t z : Vec) (h : |t e.1 + z e.1| ≤ radius) :
    |project e t + project e z| ≤ 2*radius := by
  unfold project
  split
  · linarith [abs_nonneg (t e.1 + z e.1)]
  · rw [← neg_add,abs_neg]; linarith [abs_nonneg (t e.1 + z e.1)]

theorem project_dist (e : Fin 3 × Bool) (t z : Vec) : |project e t - project e z| =
    |t e.1 - z e.1| := by
  unfold project
  split
  · rfl
  · rw [neg_sub_neg,abs_sub_comm]

theorem projection_sum (t v : Vec) (ht : dot t t = 1) (hv : dot v v = 1) :
    (∑ e : Fin 3 × Bool, halfSq (project e t + project e v)) = kernel t v := by
  rw [Fintype.sum_prod_type,kernel_signed t v ht hv]
  apply Finset.sum_congr rfl
  intro i _
  simp [project,add_comm]

theorem coord_dist (t z : Vec) (i : Fin 3) (hd : distSq t z ≤ (radius/10)^2) :
    |t i - z i| ≤ radius := by
  have he := Finset.single_le_sum (s := Finset.univ) (f := fun j => (t j-z j)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  unfold distSq radius at *
  nlinarith [sq_abs (t i-z i)]

theorem remote_cap (t z w u : Vec) (ht : dot t t = 1) (hz : dot z z = 1)
    (hw : dot w w = 1) (hu : dot u u = 1) (hzw : dot z w = 0)
    (ha : kernel t z < radius^2/2) (hd : distSq w u ≤ (1/32)^2) :
    (3/32)^2/2 ≤ kernel t u := by
  have h₁ : 0 ≤ ∑ i, ((t i + z i) + (w i-u i))^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h₂ : 0 ≤ ∑ i, ((t i + z i) + (t i+u i))^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h₃ : 0 ≤ ∑ i, ((w i - u i) - (t i+u i))^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  simp only [distSq,kernel,dot,Fin.sum_univ_three,radius] at *
  linarith

structure Matching (T : Transport N U) (y₀ : Y) (I : Type) [Fintype I]
    extends Partition T.mass I sizeBound where
  z : I → Vec
  b : I → Vec
  h : I → U → ℝ
  card : (Fintype.card I : ℝ) ≤ sizeBound
  unit : ∀ i, dot (z i) (z i) = 1
  unit_b : ∀ i, dot (b i) (b i) = 1
  orthogonal : ∀ i, dot (z i) (b i) = 0
  cap_nonneg : ∀ i u, 0 ≤ h i u
  cap_total : ∀ i, ∑ u, h i u = 1
  cap_bound : ∀ i u, h i u ≤ 4096*T.mass u
  cap : ∀ i u, h i u ≠ 0 → distSq (b i) (T.v y₀ u) ≤ (1/32)^2
  near : ∀ y u, distSq (z (cell u)) (T.v y u) ≤ (radius/10)^2
  close : ∀ y u i, |T.v y u i - T.v y₀ u i| ≤ displacement

namespace Matching
variable (C : Matching T y₀ I) (M : X → Ensemble A)

def bad (i : I) (x : X) (a : A) := kernel ((M x).t a) (C.z i) < radius^2/2

def part (i : I) (u : U) : ℝ := if C.cell u = i then T.mass u else 0

theorem part_nonneg (i : I) (u : U) : 0 ≤ C.part i u := by
  unfold part; split <;> [exact T.nonneg u;exact le_rfl]

theorem part_le (i : I) (u : U) : C.part i u ≤ T.mass u := by
  unfold part; split <;> [exact le_rfl;exact T.nonneg u]

theorem t_bound (i : I) (e : Fin 3 × Bool) (y : Y) (u : U) (hw : C.part i u ≠ 0) :
    project e (T.v y u) - project e (C.z i) ≤ radius := by
  have hi : C.cell u = i := by by_contra h; simp [part,h] at hw
  subst i
  apply (le_abs_self _).trans
  rw [project_dist,abs_sub_comm]
  exact coord_dist _ _ _ (C.near y u)

def sector (i : I) (e : Fin 3 × Bool) : Sector M Y U radius where
  R := shared M (C.z i) (C.b i) (C.unit i) (C.unit_b i)
  w := C.part i
  h := C.h i
  active := C.bad M i
  s x a := project e ((M x).t a) + project e (C.z i)
  t y u := project e (T.v y u) - project e (C.z i)
  t₀ u := project e (T.v y₀ u) - project e (C.z i)
  radius := by unfold radius; positivity
  weight := C.part_nonneg i
  positive := C.cap_nonneg i
  total := C.cap_total i
  s_bound x a ha := project_bound _ _ _ (near_coord ((M x).unit a) (C.unit i)
    (by unfold radius; positivity) (le_of_lt ha) e.1)
  t_bound := C.t_bound i e
  t₀_bound := C.t_bound i e y₀
  shared_bound := shared_bound M _ _ (C.unit i) (C.unit_b i)

theorem clear (x : X) (a : A) (u : U) (h : kernel ((M x).t a) (T.v y₀ u) < (3/32)^2/2)
    (i : I) (e : Fin 3 × Bool) : Sector.Grid.Clear (C.sector M i e) x a u := by
  have hv : dot (T.v y₀ u) (T.v y₀ u) = 1 := (N y₀).unit _
  have ht := (M x).unit a
  have hz := C.unit i
  have hw := C.unit_b i
  have ho := C.orthogonal i
  constructor
  · by_cases he : (C.sector M i e).R.prob x a = 0
    · exact Or.inl he
    have hf := shared_support M (C.z i) (C.b i) hz hw x a he
    right
    constructor
    · change C.part i u = 0
      unfold part
      split
      · rename_i hi
        have hd := C.near y₀ u
        rw [hi] at hd
        exact (h.not_ge (safe_near ht hz hw hv (by linarith) hf
          (hd.trans (by norm_num [radius])))).elim
      · rfl
    · change C.h i u = 0
      by_contra hu
      exact h.not_ge (safe_near ht hw hz hv (by rw [dot_comm,ho]; norm_num)
        (safe_swap hf) (C.cap i u hu))
  · intro ha
    change C.h i u = 0
    by_contra hu
    exact h.not_ge (remote_cap _ _ _ _ ht hz hw hv ho ha (C.cap i u hu))

end Matching
end
end SingleCopyGisin.Svetlichny
