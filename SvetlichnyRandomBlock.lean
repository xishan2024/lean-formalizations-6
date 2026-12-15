module

public import SvetlichnyRotations

@[expose] public section

namespace SingleCopyGisin.Svetlichny.Rotation
open scoped BigOperators
noncomputable section

variable {m d : ℕ} [NeZero m]

def unit (i : Fin 2) : Ray 2 :=
  ⟨fun j => if i = j then 1 else 0, by
    fin_cases i <;> simp [energy,Fin.sum_univ_two]⟩

def row (x : Ray 2) (i : Fin 2) : Pair := act (unit i).val x.val

theorem row_gram (x : Ray 2) (j k : Fin 2) :
    ∑ i, star (row x i j) * row x i k = if j = k then 1 else 0 := by
  have h := congrArg Complex.ofReal x.property
  simp only [energy,Fin.sum_univ_two,Complex.ofReal_add,Complex.sq_norm,
    Complex.normSq_eq_conj_mul_self,Complex.ofReal_one] at h
  fin_cases j <;> fin_cases k <;> simp [row,unit,act,Fin.sum_univ_two]
  all_goals first | linear_combination h | ring

def factor (m : ℕ) := (Real.sqrt (m:ℝ))⁻¹

theorem factor_sq (m : ℕ) : factor m ^ 2 = (m:ℝ)⁻¹ := by
  rw [factor,inv_pow,Real.sq_sqrt (by positivity)]

variable (e : Word (triple d) ≃ Fin m × Fin 2)

def encode (s : Fin m → Ray 2) : Encoder (triple d) where
  row z j := (factor m : ℂ) * row (s (e z).1) (e z).2 j
  complete j k := by
    rw [← e.symm.sum_comp,Fintype.sum_prod_type]
    simp only [Equiv.apply_symm_apply]
    have he (i) : (∑ l, star ((factor m : ℂ)*row (s i) l j) *
        ((factor m : ℂ)*row (s i) l k)) =
        (↑((m:ℝ)⁻¹) : ℂ) * if j = k then 1 else 0 := by
      rw [← row_gram (s i) j k,Finset.mul_sum,← factor_sq,Complex.ofReal_pow]
      apply Finset.sum_congr rfl
      intro l _
      rw [star_mul,Complex.star_def,Complex.conj_ofReal]
      ring
    simp only [he]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      Complex.ofReal_inv,Complex.ofReal_natCast,← mul_assoc]
    rw [mul_inv_cancel₀ (by exact_mod_cast NeZero.ne m),one_mul]

theorem act_sum {I : Type} [Fintype I] (u : I → Pair) (c : I → ℂ) (v : Pair) :
    act (fun j => ∑ i, c i * u i j) v = fun j => ∑ i, c i * act (u i) v j := by
  funext j
  fin_cases j <;> simp [act,Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    mul_add,mul_sub,mul_assoc]

theorem rotate_row (s : Fin m → Ray 2) (v : Ray 2) (z : Word (triple d)) :
    (encode e (fun i => mul (s i) v)).row z = act ((encode e s).row z) v.val := by
  funext j
  simp only [encode,row,mul,← assoc]
  fin_cases j <;> simp [act] <;> ring

theorem rotate_projection (s : Fin m → Ray 2) (v : Ray 2) (u : Fin 3 → Ray d) :
    projectRay (encode e (fun i => mul (s i) v)) u = act (projectRay (encode e s) u) v.val := by
  unfold projectRay
  rw [act_sum (encode e s).row]
  simp only [rotate_row]

theorem gap_sum (s t : Fin m → Ray 2) :
    ∑ z, gap ((encode e s).row z) ((encode e t).row z) =
      (m:ℝ)⁻¹ * ∑ i, 2*D (s i) (t i) := by
  rw [← e.symm.sum_comp,Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he (j) : gap ((encode e s).row (e.symm (i,j))) ((encode e t).row (e.symm (i,j))) =
      (m:ℝ)⁻¹*D (s i) (t i) := by
    simp only [encode,Equiv.apply_symm_apply,gap,← mul_sub]
    rw [← factor_sq,← left (unit j) (s i) (t i)]
    simp only [D,mul,row,gap,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,
      sq_abs,Finset.mul_sum]
  simp only [he,Fin.sum_univ_two]
  ring

theorem D_le (x y : Ray 2) : D x y ≤ 4 := by
  have h (i) : ‖x.val i - y.val i‖^2 ≤ 2*‖x.val i‖^2 + 2*‖y.val i‖^2 := by
    have ht := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (x.val i) (y.val i)) 2
    linarith [sq_nonneg (‖x.val i‖-‖y.val i‖)]
  have he := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at he
  have hx := x.property
  have hy := y.property
  unfold energy at hx hy
  unfold D gap
  linarith

end
end SingleCopyGisin.Svetlichny.Rotation
