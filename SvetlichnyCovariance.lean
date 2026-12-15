module

public import SvetlichnyMarkov
public import SvetlichnyExistence

@[expose] public section

namespace SingleCopyGisin.Svetlichny
open scoped BigOperators
open Filter
noncomputable section

namespace RankOne

theorem exp_half : Real.exp (1/2) < 5/3 := by
  have h := pow_le_pow_left₀ (Real.exp_pos _).le
    (Real.exp_bound_div_one_sub_of_interval (x := 1/64) (by norm_num) (by norm_num)) 32
  rw [← Real.exp_nat_mul,show (↑(32:ℕ):ℝ)*(1/64) = 1/2 by norm_num] at h
  exact h.trans_lt (by norm_num)

theorem exp_two_thirds : Real.exp (2/3) < 2 := by
  have h := pow_le_pow_left₀ (Real.exp_pos _).le
    (Real.exp_bound_div_one_sub_of_interval (x := 1/48) (by norm_num) (by norm_num)) 32
  rw [← Real.exp_nat_mul,show (↑(32:ℕ):ℝ)*(1/48) = 2/3 by norm_num] at h
  exact h.trans_lt (by norm_num)

theorem factor_bound {a : ℕ} (ha : 0 < a) :
    factor (a^2) a (2*a) ^ (a^3) ≤ Real.exp (2/3) ^ a := by
  have ha' : 0 < (a : ℝ) := by positivity
  have he : (1+(2*(a:ℝ))⁻¹)^a ≤ 5/3 := by
    apply le_trans (b := Real.exp ((2*(a:ℝ))⁻¹)^a)
    · exact pow_le_pow_left₀ (by positivity) (by rw [add_comm]; exact Real.add_one_le_exp _) _
    rw [← Real.exp_nat_mul,show (a : ℝ)*(2*(a:ℝ))⁻¹ = 1/2 by field_simp]
    exact exp_half.le
  have hf : factor (a^2) a (2*a) ≤ Real.exp ((2/3)*((a:ℝ)^2)⁻¹) := by
    unfold factor
    push_cast
    apply le_trans _ (Real.add_one_le_exp _)
    linarith [mul_le_mul_of_nonneg_right he (show 0 ≤ ((a:ℝ)^2)⁻¹ by positivity)]
  have hf' : 0 ≤ factor (a^2) a (2*a) := by
    have hx := one_le_pow₀ (show 1 ≤ 1+(2*(a:ℝ))⁻¹ by simp [ha'.le]) (n := a)
    exact add_nonneg zero_le_one (mul_nonneg (sub_nonneg.mpr hx) (by positivity))
  refine (pow_le_pow_left₀ hf' hf _).trans_eq ?_
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,Nat.cast_pow]
  congr 1
  field_simp

theorem sample_tail {a : ℕ} [NeZero a] :
    CovarianceTail (a^2) (a^3) ((↑(a^2 : ℕ) : ℝ)*(Real.exp (2/3)/2)^a) := by
  intro A _ M
  have ha := Nat.pos_of_ne_zero (NeZero.ne a)
  have h : ((2:ℕ):ℝ)*(↑(a^3 : ℕ) : ℝ)/(↑(a^2 : ℕ) : ℝ) = 2*(a:ℝ) := by
    push_cast
    field_simp
  rw [h]
  have hs := tail M (by positivity : (0:ℝ) < 2*a) (by positivity : (0:ℝ) ≤ 2*a) a (a^3)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2*(a:ℝ)+2*a)^a)
  refine hs.trans ((mul_le_mul_of_nonneg_right (factor_bound ha) (by positivity)).trans_eq ?_)
  rw [show (2*(a:ℝ)+2*a) = 2*(2*a) by ring,mul_pow (2:ℝ) (2*a),div_pow]
  field_simp

end RankOne

theorem covariance_decay : CovarianceDecay := by
  refine ⟨Real.exp (2/3)/2,by positivity,(div_lt_one (by norm_num : (0:ℝ) < 2)).mpr
    RankOne.exp_two_thirds,?_⟩
  exact Eventually.of_forall fun a _ => RankOne.sample_tail

theorem Tests.encodings {R : Type} [Fintype R] {S : R → Vec → Prop}
    {m : ℕ} {w : R → ℝ} {L : ℝ} (F : Tests S) (C : Tiling w S m)
    (hw : ∀ i, 0 < w i) (hr : F.Regular L) (hv : F.EncodingDecay w) :
    ∀ᶠ j : ℕ in atTop, ∃ (V : Encoder (triple (2^(j*2)))) (W : Encoder (qubits (3*(j*2)))),
      (Genuine (encoded V) ∧ POVMLocal V ∧ FrameLocal V) ∧
        (Genuine (encoded W) ∧ POVMLocal W ∧ FrameLocal W) :=
  F.four_and_qubits C hw hr covariance_decay hv

end
end SingleCopyGisin.Svetlichny
