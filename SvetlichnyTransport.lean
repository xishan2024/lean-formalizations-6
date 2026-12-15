module

public import SvetlichnyAbsorb
public import SvetlichnyThreshold

@[expose] public section

namespace SingleCopyGisin.Svetlichny

open scoped BigOperators
noncomputable section

variable {X Y A B U I L : Type} [Fintype A] [Fintype B] [Fintype U] [Fintype I] [Fintype L]

def law (M : X → Ensemble A) (N : Y → Ensemble B) : Table X Y A B :=
  fun x y a b => (M x).p a * (N y).p b * kernel ((M x).t a) ((N y).t b)

structure Transport (N : Y → Ensemble B) (U : Type) [Fintype U] [DecidableEq B] where
  mass : U → ℝ
  nonneg : ∀ u, 0 ≤ mass u
  total : ∑ u, mass u = 1
  label : Y → U → B
  sends : ∀ y b, ∑ u, (if label y u = b then mass u else 0) = (N y).p b

def density (M : X → Ensemble A) (w : U → ℝ) (v : U → Vec) (x : X) (a : A) (u : U) :=
  (M x).p a * w u * kernel ((M x).t a) (v u)

omit [Fintype U] in
theorem density_sum (M : X → Ensemble A) (w : U → ℝ) (v : U → Vec) (x : X) (u : U) :
    ∑ a, density M w v x a u = w u := by
  simp only [density, mul_right_comm ((M x).p _) (w u), ← Finset.sum_mul,mean_kernel,one_mul]

namespace Transport
variable [DecidableEq B] {N : Y → Ensemble B}

def v (T : Transport N U) (y : Y) (u : U) : Vec := (N y).t (T.label y u)
def lifted (T : Transport N U) (M : X → Ensemble A) : Table X Y A U :=
  fun x y => density M T.mass (T.v y) x

theorem lifted_total (T : Transport N U) (M : X → Ensemble A) (x : X) (y : Y) :
    ∑ a, ∑ u, T.lifted M x y a u = 1 := by
  rw [Finset.sum_comm]
  simp only [lifted,density_sum,T.total]

theorem report [DecidableEq A] (T : Transport N U) (M : X → Ensemble A)
    (h : Local (T.lifted M)) : Local (law M N) := by
  have he : coarsen (T.lifted M) (fun _ => id) T.label = law M N := by
    funext x y a b
    unfold coarsen
    rw [Finset.sum_comm]
    calc
      _ = ∑ u, (M x).p a * (if T.label y u = b then T.mass u else 0) *
          kernel ((M x).t a) ((N y).t b) := by
        apply Finset.sum_congr rfl
        intro u _
        by_cases hu : T.label y u = b <;> simp [hu,lifted,density,v]
      _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum,T.sends]; rfl
  rw [← he]
  exact h.coarsen _ _

end Transport

structure Layer (X Y A U : Type) [Fintype A] [Fintype U] where
  P : Pad U
  R : Response X A
  F : X → A → ℝ
  g : Y → U → ℝ
  g₀ : U → ℝ
  nonneg : ∀ x a, 0 ≤ F x a
  mean : ∀ x, ∑ a, F x a ≤ 1
  lower : ∀ y u, 0 ≤ g y u
  upper : ∀ y u, g y u ≤ P.D u

def Layer.value (E : Layer X Y A U) := E.P.complete E.R E.F E.g
def Layer.base (E : Layer X Y A U) (x : X) (a : A) (u : U) :=
  E.P.complete E.R E.F (fun _ : Unit => E.g₀) x () a u

def remainder (M : X → Ensemble A) (w : U → ℝ) (z : U → Vec) (E : L → Layer X Y A U)
    (x : X) (a : A) (u : U) := density M w z x a u - ∑ l, (E l).base x a u

theorem remainder_sum (M : X → Ensemble A) (w : U → ℝ) (z : U → Vec)
    (E : L → Layer X Y A U) (x : X) (u : U) :
    ∑ a, remainder M w z E x a u = w u - ∑ l, (E l).P.W u := by
  simp only [remainder,Finset.sum_sub_distrib,density_sum]
  rw [Finset.sum_comm]
  simp only [Layer.base,Pad.complete_right]

theorem local_of_layers [DecidableEq B] {N : Y → Ensemble B}
    (M : X → Ensemble A) (T : Transport N U) (z : U → Vec)
    (E : L → Layer X Y A U) (H : I → Correction X Y A U) (x₀ : X) (y₀ : Y)
    (hd : ∀ x y a u, T.lifted M x y a u - density M T.mass z x a u -
      ∑ l, ((E l).value x y a u - (E l).base x a u) =
        ∑ i, (H i).f x a * (H i).g y u)
    (hb : ∀ x a u, ∑ i, (H i).reserve x a u ≤ remainder M T.mass z E x a u) :
    Local (law M N) := by
  classical
  have hE : InCone (∑ l, (E l).value) :=
    cone_sum _ _ fun l _ => (E l).P.complete_cone (E l).R
      (E l).nonneg (E l).mean (E l).lower (E l).upper
  have hJ := absorb_sum H (remainder M T.mass z E) x₀ (fun x u => by
    rw [remainder_sum,remainder_sum]) hb
  apply T.report M
  refine InCone.local_of_total ?_ x₀ y₀ (T.lifted_total M x₀ y₀)
  convert hE.add hJ using 1
  funext x y a u
  simp only [Pi.add_apply,Finset.sum_apply,remainder,← hd,Finset.sum_sub_distrib]
  ring

end
end SingleCopyGisin.Svetlichny
