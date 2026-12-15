module

public import SvetlichnyRandomBlock

@[expose] public section

namespace SingleCopyGisin.Svetlichny.Rotation
open scoped BigOperators
noncomputable section

variable {A : Type} [Fintype A] [Nonempty A] {m d : ℕ}

def signs (x : A → Ray 2) (p : A × Bool) : Ray 2 :=
  if p.2 then x p.1 else ⟨-(x p.1).val,by simpa [energy] using (x p.1).property⟩

theorem plus_minus (u v : Pair) : energy (u+v) + energy (-u+v) = 2*(energy u + energy v) := by
  simp [energy,Fin.sum_univ_two,Complex.sq_norm,Complex.normSq_apply]
  ring

theorem signed_mean (x : A → Ray 2) (u v : Pair) :
    (Distribution.uniform (A × Bool)).mean (fun p => energy (act u (signs x p).val+v)) =
      energy u + energy v := by
  let Q := Distribution.uniform (A × Bool)
  rw [← Q.mean_const (energy u + energy v)]
  unfold Distribution.mean
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  have he : act u (-(x a).val) = -act u (x a).val := by
    funext i
    fin_cases i <;> simp [act] <;> ring
  simp only [Q,Distribution.uniform,Fintype.sum_bool,signs,Bool.false_eq_true,ite_false,ite_true,
    he,← mul_add,plus_minus,norm_act,(x a).property,mul_one,two_mul]

theorem signed_sum (x : A → Ray 2) (u : Fin m → Pair) :
    ((Distribution.uniform (A × Bool)).sample m).mean (fun s =>
      energy (∑ i, act (u i) (signs x (s i)).val)) = ∑ i, energy (u i) := by
  let P := Distribution.uniform (A × Bool)
  induction m with
  | zero =>
    simp only [Finset.univ_eq_empty,Finset.sum_empty,Distribution.mean_const]
    simp [energy]
  | succ m ih =>
    rw [P.head_mean,Fin.sum_univ_succ]
    simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,P,signed_mean]
    rw [Distribution.mean_add,Distribution.mean_const,ih (fun i => u i.succ)]

variable [NeZero m] (e : Word (triple d) ≃ Fin m × Fin 2)

def random (x : A → Ray 2) (s : Fin m → A × Bool) := encode e fun i => signs x (s i)

theorem mean_energy (x : A → Ray 2) (u : Fin 3 → Ray d) :
    ((Distribution.uniform (A × Bool)).sample m).mean
      (fun s => energy (projectRay (random e x s) u)) = (m:ℝ)⁻¹ := by
  let y := fun i j => (factor m : ℂ)*productRay u (e.symm (i,j))
  have he (s : Fin m → A × Bool) :
      projectRay (random e x s) u = ∑ i, act (y i) (signs x (s i)).val := by
    funext j
    rw [projectRay,← e.symm.sum_comp,Fintype.sum_prod_type,Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    simp only [random,encode,Equiv.apply_symm_apply,Fin.sum_univ_two,row,unit,y]
    fin_cases j <;> simp [act] <;> ring
  simp_rw [he]
  rw [signed_sum]
  have hh := productRay_unit u
  unfold energy at hh
  rw [← e.symm.sum_comp,Fintype.sum_prod_type] at hh
  simp only [energy,y,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,factor_sq,
    ← Finset.mul_sum,hh,mul_one]

omit [Fintype A] [Nonempty A] in
theorem sign_right (x : A → Ray 2) (v : Ray 2) (p : A × Bool) :
    mul (signs x p) v = signs (fun i => mul (x i) v) p := by
  obtain ⟨a,_|_⟩ := p
  · apply Subtype.ext
    funext i
    fin_cases i <;> simp [signs,mul,act] <;> ring
  · rfl

omit [Fintype A] [Nonempty A] in
theorem sign_distance (x y : A → Ray 2) (p : A × Bool) :
    D (signs x p) (signs y p) = D (x p.1) (y p.1) := by
  obtain ⟨a,_|_⟩ := p
  · simp only [D,gap,signs,Bool.false_eq_true,ite_false,Pi.neg_apply,neg_sub_neg,norm_sub_rev]
  · rfl

end
end SingleCopyGisin.Svetlichny.Rotation
