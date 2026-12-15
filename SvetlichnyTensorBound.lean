module

public import SvetlichnyConcentration

@[expose] public section

namespace SingleCopyGisin.Svetlichny
open scoped BigOperators
noncomputable section

variable {d m n : ℕ}

def contraction (s : Fin m → Fin n → Ray d) (u : (Fin m → Fin d) → ℂ) (x : Fin m → Fin n) :=
  ∑ z, (∏ i, (s i (x i)).val (z i)) * u z

theorem contraction_bound {b : ℝ} (hb : 0 ≤ b) (s : Fin m → Fin n → Ray d)
    (hs : ∀ i (v : Fin d → ℂ), ∑ j, ‖∑ a, (s i j).val a * v a‖^2 ≤ b * energy v)
    (u : (Fin m → Fin d) → ℂ) :
    energy (contraction s u) ≤ b^m * energy u := by
  induction m with
  | zero => simp [energy,contraction]
  | succ m ih =>
    let e := Fin.consEquiv (fun _ : Fin (m+1) => Fin d)
    let f := Fin.consEquiv (fun _ : Fin (m+1) => Fin n)
    let T := fun i : Fin m => s i.succ
    let v := fun a : Fin d => fun z : Fin m → Fin d => u (e (a,z))
    let g := fun x : Fin m → Fin n => fun a => contraction T (v a) x
    have he (x : Fin m → Fin n) (j : Fin n) :
        contraction s u (f (j,x)) = ∑ a, (s 0 j).val a * g x a := by
      unfold contraction
      rw [← e.sum_comp,Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro a _
      simp only [g,contraction,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      rw [Fin.prod_univ_succ]
      simp only [e,f,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ,T,v,mul_assoc]
    unfold energy
    rw [← f.sum_comp,Fintype.sum_prod_type,Finset.sum_comm]
    simp_rw [he]
    calc
      _ ≤ ∑ x, b*energy (g x) := by
        apply Finset.sum_le_sum
        exact fun x _ => by simpa using hs 0 (g x)
      _ = b * ∑ a, energy (contraction T (v a)) := by
        rw [← Finset.mul_sum]
        congr 1
        unfold energy
        rw [Finset.sum_comm]
      _ ≤ b * ∑ a, b^m * energy (v a) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
          ih T (fun i => hs i.succ) (v a)) hb
      _ = _ := by
        rw [← Finset.mul_sum,pow_succ',mul_assoc]
        conv_rhs =>
          arg 2
          arg 2
          rw [← e.sum_comp,Fintype.sum_prod_type]
        rfl

variable [NeZero n] {s : TripleSample d n}

theorem BoundedSample.contract (h : BoundedSample s) (u : Word (triple d) → ℂ) :
    (Distribution.uniform (Fin 3 → Fin n)).mean
      (fun x => ‖∑ z, productRay (Distribution.select s x) z * u z‖^2) ≤
        (8/(d:ℝ)^3)*energy u := by
  have hc := contraction_bound (b := 2*(n:ℝ)/d) (by positivity) s
    (fun i v => by simpa using h i v) u
  unfold Distribution.mean
  simp only [Distribution.uniform,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (1:ℝ) / (n:ℝ)^3)).trans_eq ?_
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  field_simp [hn]
  ring

theorem BoundedSample.projection (h : BoundedSample s) (V : Encoder (triple d)) :
    (Distribution.uniform (Fin 3 → Fin n)).mean
      (fun x => energy (projectRay V (Distribution.select s x))) ≤ 16/(d:ℝ)^3 := by
  have he (j : Fin 2) := h.contract (fun z => V.row z j)
  simp only [energy,V.norm_col,mul_one] at he
  simp only [energy,Fin.sum_univ_two,Distribution.mean,mul_add,Finset.sum_add_distrib]
  unfold Distribution.mean at he
  unfold projectRay
  simp only [div_eq_mul_inv] at *
  linarith [he 0,he 1]

theorem BoundedSample.difference (h : BoundedSample s) (V W : Encoder (triple d)) :
    (Distribution.uniform (Fin 3 → Fin n)).mean (fun x =>
      gap (projectRay V (Distribution.select s x)) (projectRay W (Distribution.select s x))) ≤
        (8/(d:ℝ)^3) * ∑ z, gap (V.row z) (W.row z) := by
  have he (j : Fin 2) := h.contract (fun z => V.row z j - W.row z j)
  simp only [energy,mul_sub,Finset.sum_sub_distrib] at he
  simp only [gap,Fin.sum_univ_two,Distribution.mean,mul_add,Finset.sum_add_distrib]
  unfold Distribution.mean at he
  exact add_le_add (he 0) (he 1)

end
end SingleCopyGisin.Svetlichny
