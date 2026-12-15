module

public import SvetlichnyBorn

@[expose] public section

namespace SingleCopyGisin.Svetlichny

open scoped BigOperators
noncomputable section

abbrev Vec := Fin 3 → ℝ
def dot (t v : Vec) := ∑ i, t i * v i
def distSq (t v : Vec) := ∑ i, (t i - v i)^2
def kernel (t v : Vec) := 1 + dot t v

structure Ensemble (A : Type) [Fintype A] where
  p : A → ℝ
  t : A → Vec
  nonneg : ∀ a, 0 ≤ p a
  total : ∑ a, p a = 1
  unit : ∀ a, dot (t a) (t a) = 1
  mean : ∀ i, ∑ a, p a * t a i = 0

variable {A B : Type} [Fintype A] [Fintype B]

def raw (u : Fin 2 → ℂ) : Vec :=
  ![(star (u 0) * u 1).re, (star (u 0) * u 1).im, (‖u 0‖^2 - ‖u 1‖^2)/2]

theorem raw_sq (M : Frame (Fin 2) A) (a : A) :
    dot (raw (M.row a)) (raw (M.row a)) = mass M a ^ 2 := by
  simp [dot, Fin.sum_univ_three, raw, mass, Fin.sum_univ_two, Complex.sq_norm,
    Complex.normSq_apply]
  ring

def direction (M : Frame (Fin 2) A) (a : A) : Vec :=
  if mass M a = 0 then ![0,0,1] else fun i => raw (M.row a) i / mass M a

theorem direction_unit (M : Frame (Fin 2) A) (a : A) :
    dot (direction M a) (direction M a) = 1 := by
  unfold direction
  split
  · simp [dot, Fin.sum_univ_three]
  · rename_i h
    simp only [dot, ← pow_two, div_pow, ← Finset.sum_div]
    rw [div_eq_iff (pow_ne_zero 2 h), one_mul]
    simpa [dot,sq] using raw_sq M a

theorem mass_direction (M : Frame (Fin 2) A) (a : A) (i : Fin 3) :
    mass M a * direction M a i = raw (M.row a) i := by
  unfold direction
  split
  · rename_i h
    have H := raw_sq M a
    rw [h,zero_pow (by decide : 2 ≠ 0)] at H
    have hi : raw (M.row a) i * raw (M.row a) i ≤ dot (raw (M.row a)) (raw (M.row a)) :=
      Finset.single_le_sum (f := fun j => raw (M.row a) j * raw (M.row a) j)
        (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
    rw [h,zero_mul]
    nlinarith
  · rename_i h
    exact mul_div_cancel₀ _ h

theorem direction_mean (M : Frame (Fin 2) A) (i : Fin 3) :
    ∑ a, mass M a * direction M a i = 0 := by
  simp_rw [mass_direction]
  have h : ∑ a, star (M.row a 0) * M.row a 1 = 0 := by simpa using M.complete 0 1
  fin_cases i
  · simpa [raw,Complex.re_sum] using congrArg Complex.re h
  · simpa [raw,Complex.im_sum] using congrArg Complex.im h
  · simp [raw, ← Finset.sum_div, Finset.sum_sub_distrib, M.norm_col]

def bloch (M : Frame (Fin 2) A) : Ensemble A :=
  ⟨mass M,direction M,mass_nonneg M,mass_total M,direction_unit M,direction_mean M⟩

def transposeDir (t : Vec) : Vec := ![t 0, -t 1, t 2]

def transposeBloch (M : Frame (Fin 2) A) : Ensemble A where
  p := mass M
  t a := transposeDir (direction M a)
  nonneg := mass_nonneg M
  total := mass_total M
  unit a := by simpa [dot,Fin.sum_univ_three,transposeDir] using direction_unit M a
  mean i := by fin_cases i <;> simp [transposeDir,direction_mean,Finset.sum_neg_distrib]

theorem born_bloch (M : Frame (Fin 2) A) (N : Frame (Fin 2) B) (a : A) (b : B) :
    pairProb M N a b =
      (bloch M).p a * (transposeBloch N).p b *
        kernel ((bloch M).t a) ((transposeBloch N).t b) := by
  have h : pairProb M N a b = mass M a * mass N b +
      dot (raw (M.row a)) (transposeDir (raw (N.row b))) := by
    simp [pairProb, mass, dot, Fin.sum_univ_three, transposeDir, raw, Fin.sum_univ_two,
      Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [h]
  simp [bloch,transposeBloch,kernel,dot,Fin.sum_univ_three,transposeDir, ← mass_direction]
  ring

theorem kernel_eq (t v : Vec) (ht : dot t t = 1) (hv : dot v v = 1) :
    kernel t v = (∑ i, (t i + v i)^2)/2 := by
  simp only [kernel,dot,Fin.sum_univ_three] at *
  linarith

theorem mean_kernel (M : Ensemble A) (v : Vec) :
    ∑ a, M.p a * kernel (M.t a) v = 1 := by
  simp only [kernel,dot,mul_add,mul_one,Finset.sum_add_distrib,M.total,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [← mul_assoc,← Finset.sum_mul,M.mean,zero_mul,Finset.sum_const_zero,add_zero]

end
end SingleCopyGisin.Svetlichny
