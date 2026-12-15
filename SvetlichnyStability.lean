module

public import SvetlichnyPerturbation

@[expose] public section

namespace SingleCopyGisin.Svetlichny

open scoped BigOperators
noncomputable section

variable {X Y A B U L I : Type} [Fintype A] [Fintype B] [Fintype U] [Fintype L]
variable [DecidableEq B] {M : X → Ensemble A} {N : Y → Ensemble B}
variable {K ε δ r : ℝ}

theorem Transport.left (T : Transport N U) (M : X → Ensemble A) (x : X) (y : Y) (a : A) :
    ∑ u, T.lifted M x y a u = (M x).p a := by
  calc
    _ = ∑ b, (∑ u, if T.label y u = b then T.mass u else 0) *
        kernel ((N y).t b) ((M x).t a) * (M x).p a := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _
      simp [lifted,density,v,kernel,ite_mul,dot_comm ((N y).t (T.label y u))]
      ring
    _ = _ := by simp only [T.sends,← Finset.sum_mul,mean_kernel,one_mul]

def residual (M : X → Ensemble A) (T : Transport N U) (y₀ : Y)
    (E : L → Layer X Y A U) : Table X Y A U :=
  (fun x y a u => T.lifted M x y a u - T.lifted M x y₀ a u) - ∑ l, changeTable (E l)

theorem residual_mean (M : X → Ensemble A) (T : Transport N U) (y₀ : Y)
    (E : L → Layer X Y A U) (x : X) (y : Y) (u : U) :
    ∑ a, residual M T y₀ E x y a u = 0 := by
  simp only [residual,Pi.sub_apply,Finset.sum_apply,Finset.sum_sub_distrib,
    Transport.lifted,density_sum]
  rw [Finset.sum_comm]
  simp only [changeTable,Layer.value,Layer.base,Finset.sum_sub_distrib,Pad.complete_right,
    sub_self,Finset.sum_const_zero]

theorem residual_integral (M : X → Ensemble A) (T : Transport N U) (y₀ : Y)
    (E : L → Layer X Y A U) (x : X) (y : Y) (a : A) :
    ∑ u, residual M T y₀ E x y a u = 0 := by
  simp only [residual,Pi.sub_apply,Finset.sum_apply,Finset.sum_sub_distrib,T.left]
  rw [Finset.sum_comm]
  simp only [changeTable,Layer.value,Layer.base,Finset.sum_sub_distrib,Pad.complete_left,
    sub_self,Finset.sum_const_zero]

variable [Fintype I] [DecidableEq I]

theorem stable (M : X → Ensemble A) (T : Transport N U) (x₀ : X) (y₀ : Y)
    (E : L → Layer X Y A U) (P : Partition T.mass I K) (D : Routes M I)
    (hδ : 0 ≤ δ) (hv : ∀ y u i, |T.v y u i - T.v y₀ u i| ≤ δ)
    (he : small M T.mass (∑ l, changeTable (E l)) ε)
    (hz : ∀ x y a u, D.bad (P.cell u) x a → T.lifted M x y a u = ∑ l, (E l).value x y a u)
    (hb : ∀ x a u, D.bad (P.cell u) x a → T.lifted M x y₀ a u = ∑ l, (E l).base x a u)
    (hj : ∀ x a u, ¬ D.bad (P.cell u) x a →
      r*(M x).p a*T.mass u ≤ remainder M T.mass (T.v y₀) E x a u)
    (hc : (Fintype.card I : ℝ)*((1+2*(Fintype.card I : ℝ)^2)*380*K)*(3*δ+ε) ≤ r) :
    Local (law M N) := by
  have hs : small M T.mass (residual M T y₀ E) (3*δ + ε) :=
    (small_kernel M T.nonneg (T.v y₀) T.v hδ hv).sub he
  have h0 (x : X) (y : Y) (a : A) (u : U) (ha : D.bad (P.cell u) x a) :
      residual M T y₀ E x y a u = 0 := by
    simp only [residual,Pi.sub_apply,Finset.sum_apply,changeTable,Finset.sum_sub_distrib]
    rw [hz x y a u ha,hb x a u ha,sub_self]
  have H := (D.fits P hs (residual_mean M T y₀ E) (residual_integral M T y₀ E) h0).mono
    T.nonneg hc
  obtain ⟨n,Q,hQ,hbQ,hzQ⟩ := H
  refine local_of_layers M T (T.v y₀) E Q x₀ y₀ ?_ ?_
  · intro x y a u
    simpa only [residual,Pi.sub_apply,Finset.sum_apply,changeTable,Transport.lifted]
      using hQ x y a u
  · intro x a u
    by_cases ha : D.bad (P.cell u) x a
    · rw [hzQ x a u ha,remainder,← hb x a u ha]
      exact (sub_self _).ge
    · exact (hbQ x a u).trans (hj x a u ha)

end
end SingleCopyGisin.Svetlichny
