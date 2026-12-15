module

public import SvetlichnyBloch

@[expose] public section

namespace SingleCopyGisin.Svetlichny

open scoped BigOperators
noncomputable section

theorem dot_comm (v w : Vec) : dot v w = dot w v := by simp [dot,mul_comm]

theorem dot_le_one (v w : Vec) (hv : dot v v = 1) (hw : dot w w = 1) : dot v w ≤ 1 := by
  have h : 0 ≤ ∑ i, (v i - w i)^2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  simp only [dot,Fin.sum_univ_three] at *
  linarith

def safe (t z w : Vec) : Prop := -(1/4 : ℝ) ≤ dot t z + dot t w

theorem safe_swap {t z w : Vec} (h : safe t z w) : safe t w z := by
  simpa [safe,add_comm] using h

theorem safe_lower {t z w : Vec} (ht : dot t t = 1) (hz : dot z z = 1)
    (hw : dot w w = 1) (hzw : -(1/2 : ℝ) ≤ dot z w) (h : safe t z w) :
    1/128 ≤ kernel t z := by
  have hn : 0 ≤ ∑ i, (16*(t i+z i)-(z i+w i))^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hle := dot_le_one z w hz hw
  simp only [safe,kernel,dot,Fin.sum_univ_three] at *
  linarith

theorem safe_near {t z w u : Vec} (ht : dot t t = 1) (hz : dot z z = 1)
    (hw : dot w w = 1) (hu : dot u u = 1)
    (hzw : -(1/2 : ℝ) ≤ dot z w) (h : safe t z w) (hd : distSq z u ≤ (1/32)^2) :
    (3/32)^2 / 2 ≤ kernel t u := by
  have he := safe_lower ht hz hw hzw h
  have hn : 0 ≤ ∑ i, (t i + u i - 3*(z i-u i))^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  simp only [distSq,kernel,dot,Fin.sum_univ_three] at *
  linarith

theorem allowed_near {t z u : Vec} {r : ℝ} (ht : dot t t = 1) (hz : dot z z = 1)
    (hu : dot u u = 1) (h : r^2/2 ≤ kernel t z) (hd : distSq z u ≤ (r/10)^2) :
    r^2/4 ≤ kernel t u := by
  have hn : 0 ≤ ∑ i, (t i + u i - 2*(z i-u i))^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  simp only [distSq,kernel,dot,Fin.sum_univ_three] at *
  linarith [sq_nonneg r]

theorem near_coord {t z : Vec} (ht : dot t t = 1) (hz : dot z z = 1)
    {r : ℝ} (hr : 0 ≤ r) (h : kernel t z ≤ r^2/2) (i : Fin 3) : |t i+z i| ≤ r := by
  rw [kernel_eq t z ht hz] at h
  have he := Finset.single_le_sum (s := Finset.univ) (f := fun j => (t j+z j)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  nlinarith [sq_abs (t i+z i)]

variable {X A : Type} [Fintype A]

def safeMass (M : Ensemble A) (z w : Vec) (a : A) : ℝ := by
  classical
  exact if safe (M.t a) z w then M.p a else 0

theorem mean_dot (M : Ensemble A) (z : Vec) : ∑ a, M.p a * dot (M.t a) z = 0 := by
  simpa [kernel,mul_add,Finset.sum_add_distrib,M.total] using mean_kernel M z

theorem safe_mass_lower (M : Ensemble A) (z w : Vec) (hz : dot z z = 1)
    (hw : dot w w = 1) : 1/9 ≤ ∑ a, safeMass M z w a := by
  classical
  have he (a : A) : M.p a + 4 * (M.p a * dot (M.t a) z + M.p a * dot (M.t a) w)
      ≤ 9 * safeMass M z w a := by
    unfold safeMass
    split
    · have hu := dot_le_one _ _ (M.unit a) hz
      have hv := dot_le_one _ _ (M.unit a) hw
      nlinarith [M.nonneg a]
    · rename_i hn
      unfold safe at hn
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (M.nonneg a)
        (show dot (M.t a) z + dot (M.t a) w + 1/4 ≤ 0 by linarith)]
  have h := Finset.sum_le_sum (s := Finset.univ) fun a _ => he a
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,M.total,mean_dot] at h
  linarith

def shared (M : X → Ensemble A) (z w : Vec) (hz : dot z z = 1) (hw : dot w w = 1) :
    Response X A where
  prob x a := safeMass (M x) z w a / ∑ i, safeMass (M x) z w i
  nonneg x a := by
    have h := safe_mass_lower (M x) z w hz hw
    apply div_nonneg _ (by linarith)
    unfold safeMass
    split <;> [exact (M x).nonneg a; exact le_rfl]
  total x := by
    have h := safe_mass_lower (M x) z w hz hw
    rw [← Finset.sum_div,div_self (by linarith)]

theorem shared_bound (M : X → Ensemble A) (z w : Vec) (hz : dot z z = 1) (hw : dot w w = 1)
    (x : X) (a : A) : (shared M z w hz hw).prob x a ≤ 9 * (M x).p a := by
  have h := safe_mass_lower (M x) z w hz hw
  have h' : safeMass (M x) z w a ≤ (M x).p a := by
    unfold safeMass
    split <;> [exact le_rfl; exact (M x).nonneg a]
  simp only [shared]
  rw [div_le_iff₀ (by linarith)]
  nlinarith [(M x).nonneg a]

theorem shared_support (M : X → Ensemble A) (z w : Vec) (hz : dot z z = 1) (hw : dot w w = 1)
    (x : X) (a : A) (h : (shared M z w hz hw).prob x a ≠ 0) :
    safe ((M x).t a) z w := by
  by_contra hn
  simp [shared,safeMass,hn] at h

end
end SingleCopyGisin.Svetlichny
