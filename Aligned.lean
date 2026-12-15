module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic

@[expose] public section

namespace SingleCopyGisin.Aligned
open scoped BigOperators
variable {I : Type} [DecidableEq I]

abbrev Tensor (I : Type) := (I → Fin 2) → ℂ
abbrev Mat := Fin 2 → Fin 2 → ℂ

noncomputable def act (i : I) (M : Mat) (ψ : Tensor I) : Tensor I :=
  fun z => ∑ a : Fin 2, M (z i) a * ψ (Function.update z i a)

theorem act_commute {i j : I} (hij : i ≠ j) (M N : Mat) (ψ : Tensor I) :
    act i M (act j N ψ) = act j N (act i M ψ) := by
  classical
  funext z
  simp only [act, Finset.mul_sum, Function.update_of_ne, hij, Ne.symm hij]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  have h : Function.update (Function.update z i a) j b =
      Function.update (Function.update z j b) i a := by
    funext x
    by_cases hi : x = i
    · subst x
      simp [hij]
    · by_cases hj : x = j
      · subst x
        simp [Ne.symm hij]
      · simp [hi,hj]
  rw [h, Function.update_of_ne (Ne.symm hij), Function.update_of_ne hij]
  ring

noncomputable def mul (M N : Mat) : Mat := fun i j => ∑ a : Fin 2, M i a * N a j

theorem act_mul (i : I) (M N : Mat) (ψ : Tensor I) :
    act i M (act i N ψ) = act i (mul M N) ψ := by
  classical
  funext z
  simp only [act, Function.update_self, Function.update_idem, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul, Finset.sum_mul, mul_assoc]

theorem commutator_kills_of_agreement {a b c : I} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (U W V Z : Mat) (ψ : Tensor I)
    (hU : act a U ψ = act b W ψ) (hV : act a V ψ = act c Z ψ) :
    act a (mul U V) ψ = act a (mul V U) ψ := by
  calc
    act a (mul U V) ψ = act a U (act a V ψ) := (act_mul a U V ψ).symm
    _ = act c Z (act a U ψ) := by rw [hV, act_commute hac]
    _ = act b W (act c Z ψ) := by rw [hU, act_commute hbc.symm]
    _ = act b W (act a V ψ) := by rw [hV]
    _ = act a V (act b W ψ) := act_commute hab.symm W V ψ
    _ = act a (mul V U) ψ := by rw [← hU, act_mul]

theorem act_injective_of_two_columns (a : I) (ψ : Tensor I) (z w : I → Fin 2)
    (hdet : ψ (Function.update z a 0) * ψ (Function.update w a 1) -
      ψ (Function.update w a 0) * ψ (Function.update z a 1) ≠ 0) :
    Function.Injective (fun M : Mat => act a M ψ) := by
  intro M N h
  funext i j
  let z0 := ψ (Function.update z a 0)
  let z1 := ψ (Function.update z a 1)
  let w0 := ψ (Function.update w a 0)
  let w1 := ψ (Function.update w a 1)
  have hz : (M i 0-N i 0)*z0 + (M i 1-N i 1)*z1 = 0 := by
    have H := congrFun h (Function.update z a i)
    simp only [act,Function.update_self,Function.update_idem, Fin.sum_univ_two] at H
    dsimp [z0,z1]
    linear_combination H
  have hw : (M i 0-N i 0)*w0 + (M i 1-N i 1)*w1 = 0 := by
    have H := congrFun h (Function.update w a i)
    simp only [act,Function.update_self,Function.update_idem, Fin.sum_univ_two] at H
    dsimp [w0,w1]
    linear_combination H
  have h0 : (M i 0-N i 0)*(z0*w1-w0*z1) = 0 := by
    linear_combination w1*hz-z1*hw
  have h1 : (M i 1-N i 1)*(z0*w1-w0*z1) = 0 := by
    linear_combination z0*hw-w0*hz
  fin_cases j
  · exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hdet)
  · exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hdet)

def sign (i : Fin 2) : ℂ := if i = 0 then 1 else -1
def diagonal : Mat := fun i j => if i = j then sign i else 0

theorem commuting_involution_eq_signed (V : Mat)
    (hcom : mul diagonal V = mul V diagonal)
    (htr : V 0 0 + V 1 1 = 0) (hsq : mul V V 0 0 = 1) :
    (V = diagonal) ∨ (V = fun i j => -diagonal i j) := by
  have h01 := congrFun (congrFun hcom 0) 1
  have h10 := congrFun (congrFun hcom 1) 0
  norm_num [mul, diagonal, sign, Fin.sum_univ_two] at h01 h10
  have z01 : V 0 1 = 0 := by linear_combination (1/2 : ℂ)*h01
  have z10 : V 1 0 = 0 := by linear_combination (-1/2 : ℂ)*h10
  have h₁ : V 1 1 = -(V 0 0) := by linear_combination htr
  simp [mul,Fin.sum_univ_two,z01,z10] at hsq
  have hm : (V 0 0-1)*(V 0 0+1)=0 := by linear_combination hsq
  rcases mul_eq_zero.mp hm with h | h
  · left
    have hv := sub_eq_zero.mp h
    funext i j
    fin_cases i <;> fin_cases j <;> norm_num [diagonal,sign,h₁,hv,z01,z10]
  · right
    have hv : V 0 0 = -1 := by linear_combination h
    funext i j
    fin_cases i <;> fin_cases j <;> norm_num [diagonal,sign,h₁,hv,z01,z10]

theorem act_diagonal (a : I) (ψ : Tensor I) (z : I → Fin 2) :
    act a diagonal ψ z = sign (z a) * ψ z := by
  classical
  unfold act diagonal
  rw [Finset.sum_eq_single (z a)]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

theorem equal_bits_of_aligned_actions (a : I) (ψ : Tensor I)
    (h : ∀ j : I, act a diagonal ψ = act j diagonal ψ)
    (z : I → Fin 2) (hz : ψ z ≠ 0) (j : I) : z a = z j := by
  have H := congrFun (h j) z
  rw [act_diagonal, act_diagonal] at H
  have eq := mul_right_cancel₀ hz H
  have inj : Function.Injective sign := by
    intro u v hu
    fin_cases u <;> fin_cases v <;> first | rfl | norm_num [sign] at hu
  exact inj eq

#print axioms commutator_kills_of_agreement
#print axioms act_injective_of_two_columns
#print axioms commuting_involution_eq_signed
#print axioms equal_bits_of_aligned_actions

theorem agreement_center_fixed {a b c : I} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (W V Z : Mat) (ψ : Tensor I)
    (faithful : Function.Injective (fun M : Mat => act a M ψ))
    (hU : act a diagonal ψ = act b W ψ) (hV : act a V ψ = act c Z ψ)
    (htr : V 0 0 + V 1 1 = 0) (hsq : mul V V 0 0 = 1) :
    (V = diagonal) ∨ (V = fun i j => -diagonal i j) :=
  commuting_involution_eq_signed V
    (faithful (commutator_kills_of_agreement hab hac hbc diagonal W V Z ψ hU hV))
    htr hsq

theorem aligned_ghz_amplitudes [Fintype I] (a : I) (ψ : Tensor I)
    (h : ∀ j : I, act a diagonal ψ = act j diagonal ψ) (z : I → Fin 2) :
    ψ z =
    (if z = (fun _ => 0) then ψ (fun _ => 0) else 0) +
    (if z = (fun _ => 1) then ψ (fun _ => 1) else 0) := by
  classical
  have distinct : (fun _ : I => (0 : Fin 2)) ≠ (fun _ : I => (1 : Fin 2)) := by
    intro h
    have hh := congrFun h a
    norm_num at hh
  by_cases h0 : z = (fun _ => 0)
  · subst z
    simp [distinct]
  by_cases h1 : z = (fun _ => 1)
  · subst z
    simp [distinct.symm]
  have hz : ψ z = 0 := by
    by_cases hp : ψ z = 0
    · exact hp
    exfalso
    have A := equal_bits_of_aligned_actions a ψ h z hp
    have cases : z a = 0 ∨ z a = 1 := by omega
    rcases cases with e | e
    · apply h0
      funext j
      exact (A j).symm.trans e
    · apply h1
      funext j
      exact (A j).symm.trans e
  simp [hz,h0,h1]

#print axioms agreement_center_fixed
#print axioms aligned_ghz_amplitudes


theorem act_neg (i : I) (M : Mat) (ψ : Tensor I) :
    act i (fun a b => -(M a b)) ψ = fun z => -act i M ψ z := by
  funext z
  simp only [act, neg_mul, Finset.sum_neg_distrib]

theorem common_center_agreement (a b : I) (hab : a ≠ b) (W : Mat) (ψ : Tensor I)
    (faithful : Function.Injective (fun M : Mat => act a M ψ))
    (ref : act a diagonal ψ = act b W ψ)
    (V Z : I → Mat)
    (hpair : ∀ c, c ≠ a → c ≠ b → act a (V c) ψ = act c (Z c) ψ)
    (htrace : ∀ c, (V c) 0 0 + (V c) 1 1 = 0)
    (hsq : ∀ c, mul (V c) (V c) 0 0 = 1) :
    ∀ c, c ≠ a → c ≠ b →
       act a diagonal ψ = act c (Z c) ψ ∨
       act a diagonal ψ = act c (fun i j => -(Z c i j)) ψ := by
  intro c hca hcb
  rcases agreement_center_fixed hab hca.symm hcb.symm W (V c) (Z c) ψ faithful ref
      (hpair c hca hcb) (htrace c) (hsq c) with h | h
  · left
    simpa only [h] using hpair c hca hcb
  · right
    have eq := hpair c hca hcb
    rw [h,act_neg] at eq
    rw [act_neg]
    funext z
    have eqz := congrFun eq z
    change -act a diagonal ψ z = act c (Z c) ψ z at eqz
    simpa only [neg_neg] using congrArg Neg.neg eqz

#print axioms common_center_agreement

end SingleCopyGisin.Aligned

