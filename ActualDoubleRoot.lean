module

public import NormalizeRankOne
public import HolomorphicQuadratic

@[expose] public section

namespace SingleCopyGisin.PairPencil
open scoped BigOperators Matrix

def quadraticMiddle (X Y : Mat2) : ℂ :=
  X 0 0 * Y 1 1 + Y 0 0 * X 1 1 - X 0 1 * Y 1 0 - Y 0 1 * X 1 0

theorem pencil_minor_quad (X Y : Mat2) (t : ℂ) :
    minor2 (fun a b => X a b + t*Y a b) =
      minor2 Y * t^2 + quadraticMiddle X Y * t + minor2 X := by
  simp [minor2,quadraticMiddle]
  ring

theorem minor_rotate (K : Fin 2 → Fin 2 → Fin 2 → ℂ) (U V : Mat2) (i : Fin 2) :
    minor2 (rotateFirst (rotateSecond K V) U i) = minor2 U * minor2 V * minor2 (K i) := by
  simp [rotateFirst,rotateSecond,Fin.sum_univ_two,minor2]
  ring

theorem minor_rotate_sum (K : Fin 2 → Fin 2 → Fin 2 → ℂ) (U V : Mat2) :
    minor2 (rotateFirst (rotateSecond K V) U 0 + rotateFirst (rotateSecond K V) U 1) =
      minor2 U * minor2 V * minor2 (K 0 + K 1) := by
  let L : Fin 2 → Fin 2 → Fin 2 → ℂ := fun _ => K 0+K 1
  have E : rotateFirst (rotateSecond K V) U 0 + rotateFirst (rotateSecond K V) U 1 =
    rotateFirst (rotateSecond L V) U 0 := by
    funext i j
    simp only [rotateFirst,rotateSecond,L,Pi.add_apply,Fin.sum_univ_two]
    ring
  rw [E,minor_rotate]

theorem minor_unitary_ne (U : Mat2) (hu : Uᴴ*U=1) : minor2 U ≠ 0 := by
  have E : minor2 (Uᴴ * U) = minor2 Uᴴ * minor2 U := by
    simp [minor2,Matrix.mul_apply,Fin.sum_univ_two]
    ring
  rw [hu] at E
  intro hz
  rw [hz,mul_zero] at E
  norm_num [minor2,Matrix.one_apply] at E

def doubleInput (r : ℂ) : Mat2 := fun i j =>
  if j=0 then (if i=0 then 1 else r) else (if i=0 then 0 else 1)

theorem double_input_eval (K : Fin 2 → Fin 2 → Fin 2 → ℂ) (r : ℂ) :
    changePencil K (doubleInput r) 0 = (fun i j => K 0 i j + r*K 1 i j) ∧
    changePencil K (doubleInput r) 1 = K 1 := by
  constructor <;> funext i j <;>
    norm_num [changePencil,doubleInput,Fin.sum_univ_two] <;> ring

theorem double_root_original_injective
    (K : Fin 2 → Fin 2 → Fin 2 → ℂ)
    (ha : minor2 (K 1) ≠ 0)
    (hd : (quadraticMiddle (K 0) (K 1))^2 - 4*minor2 (K 1)*minor2 (K 0) = 0)
    (hn : ∀ t : ℂ, (fun i j => K 0 i j + t*K 1 i j) ≠ 0) :
    Function.Injective (reducedB K) ∧ Function.Injective (reducedB (swapOutput K)) := by
  let b := quadraticMiddle (K 0) (K 1)
  let a := minor2 (K 1)
  let c := minor2 (K 0)
  let r := -b/(2*a)
  have A : a ≠ 0 := ha
  have D : b^2 - 4*a*c = 0 := hd
  let P := doubleInput r
  let K' := changePencil K P
  have e0 : K' 0 = fun i j => K 0 i j+r*K 1 i j := (double_input_eval K r).1
  have e1 : K' 1 = K 1 := (double_input_eval K r).2
  have er : minor2 (K' 0) = 0 := by
    rw [e0,pencil_minor_quad (K 0) (K 1) r]
    change a*(-b/(2*a))^2+b*(-b/(2*a))+c=0
    field_simp [A]
    linear_combination -D
  have eSum : minor2 (K' 0+K' 1) = minor2 (K' 1) := by
    rw [e0,e1]
    have E : (fun i j => K 0 i j+r*K 1 i j)+K 1 = fun i j => K 0 i j+(r+1)*K 1 i j := by
      funext i j
      simp only [Pi.add_apply]
      ring
    rw [E,pencil_minor_quad (K 0) (K 1) (r+1)]
    change a*(-b/(2*a)+1)^2+b*(-b/(2*a)+1)+c=a
    field_simp [A]
    linear_combination -D
  obtain ⟨U,V,hU,hV,α,hα,hUV⟩ := unitary_normalize_rank_one (K' 0) er (by rw [e0]; apply hn)
  let K'' := rotateFirst (rotateSecond K' V) U
  have e'' (i j : Fin 2) : K'' 0 i j = if i=0 ∧ j=0 then α else 0 := by
    rw [← hUV]
    simp only [K'',rotateFirst,rotateSecond,Fin.sum_univ_two]
    ring
  have ha'' : minor2 (K'' 1) ≠ 0 := by
    rw [show K'' 1 = rotateFirst (rotateSecond K' V) U 1 from rfl,minor_rotate,e1]
    exact mul_ne_zero (mul_ne_zero (minor_unitary_ne U hU) (minor_unitary_ne V hV)) ha
  have ht'' : minor2 (K'' 0+K'' 1) = minor2 (K'' 1) := by
    dsimp only [K'']
    rw [minor_rotate_sum,minor_rotate,eSum]
  have H := (both_pencil_traces_injective_change_output K' U V hU hV).mp
    (normalized_double_root_from_tangent K'' α hα e'' ha'' ht'')
  have hp : minor2 P ≠ 0 := by simp [P,doubleInput,minor2]
  rw [← hermitianInjective_reduce_iff,← hermitianInjective_reduce_iff] at H ⊢
  exact ⟨(hermitianInjective_changePencil K P hp).mp H.1,
    (hermitianInjective_changePencil (swapOutput K) P hp).mp
      (by simpa only [K',swapOutput_changePencil] using H.2)⟩

end SingleCopyGisin.PairPencil
#print axioms SingleCopyGisin.PairPencil.double_root_original_injective
