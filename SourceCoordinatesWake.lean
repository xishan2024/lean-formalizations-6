module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

@[expose] public section

namespace SingleCopyGisin.PairPencil

/-- The two diagonal coordinates and upper off-diagonal coordinate of a
Hermitian two-by-two matrix. -/
abbrev Herm2 := ℝ × ℝ × ℂ

/-- Reduced map in local factor-column coordinates for two simple product
roots. The single complex scalar is the overlap of the traced-out factors. -/
def overlapMap (a b : ℝ) (c : ℂ) (X : Herm2) : Herm2 :=
  (a*X.1,b*X.2.1,c*X.2.2)

theorem overlapMap_bijective_iff (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (c : ℂ) :
    Function.Bijective (overlapMap a b c) ↔ c ≠ 0 := by
  constructor
  · intro h hc
    have he : overlapMap a b c (0,0,0) = overlapMap a b c (0,0,1) := by
      simp [overlapMap,hc]
    have e := congrArg (fun x : Herm2 => x.2.2) (h.injective he)
    exact zero_ne_one e
  · intro hc
    let g (X : Herm2) : Herm2 := (X.1/a,X.2.1/b,X.2.2/c)
    have hl : Function.LeftInverse g (overlapMap a b c) := by
      rintro ⟨x,y,z⟩
      simp [g,overlapMap,mul_comm,ha,hb,hc,mul_div_cancel_right₀]
    have hr : Function.RightInverse g (overlapMap a b c) := by
      rintro ⟨x,y,z⟩
      change (a*(x/a),b*(y/b),c*(z/c)) = (x,y,z)
      rw [mul_comm a,div_mul_cancel₀ _ ha,mul_comm b,div_mul_cancel₀ _ hb,
        mul_comm c,div_mul_cancel₀ _ hc]
    exact ⟨hl.injective,hr.surjective⟩

/-- Reduced map for a double product root |00> with companion
u|01>+v|10>. The labels u,v swap when tracing the opposite party. -/
noncomputable def doubleRootMap (u v : ℂ) (X : Herm2) : Herm2 :=
  (X.1 + Complex.normSq v * X.2.1, Complex.normSq u * X.2.1, star u * X.2.2)

theorem doubleRootMap_bijective (u v : ℂ) (hu : u ≠ 0) :
    Function.Bijective (doubleRootMap u v) := by
  have hU : Complex.normSq u ≠ 0 := by simpa using hu
  have hcu : star u ≠ 0 := star_ne_zero.mpr hu
  let g (Y : Herm2) : Herm2 :=
    (Y.1 - Complex.normSq v * (Y.2.1 / Complex.normSq u),
      Y.2.1 / Complex.normSq u, Y.2.2 / star u)
  have hl : Function.LeftInverse g (doubleRootMap u v) := by
    rintro ⟨x,y,z⟩
    change (x + Complex.normSq v*y - Complex.normSq v*(Complex.normSq u*y/Complex.normSq u),
      Complex.normSq u*y/Complex.normSq u, star u*z/star u) = (x,y,z)
    rw [mul_comm (Complex.normSq u) y, mul_div_cancel_right₀ _ hU,
      mul_comm (star u) z, mul_div_cancel_right₀ _ hcu, add_sub_cancel_right]
  have hr : Function.RightInverse g (doubleRootMap u v) := by
    rintro ⟨x,y,z⟩
    change (x - Complex.normSq v*(y/Complex.normSq u) + Complex.normSq v*(y/Complex.normSq u),
      Complex.normSq u*(y/Complex.normSq u), star u*(z/star u)) = (x,y,z)
    rw [sub_add_cancel, mul_comm (Complex.normSq u), div_mul_cancel₀ _ hU,
      mul_comm (star u), div_mul_cancel₀ _ hcu]
  exact ⟨hl.injective,hr.surjective⟩

theorem doubleRoot_both_reductions (u v : ℂ) (hu : u ≠ 0) (hv : v ≠ 0) :
    Function.Bijective (doubleRootMap u v) ∧ Function.Bijective (doubleRootMap v u) :=
  ⟨doubleRootMap_bijective u v hu,doubleRootMap_bijective v u hv⟩

#print axioms overlapMap_bijective_iff
#print axioms doubleRoot_both_reductions

def hermEntry (X : Herm2) (i j : Fin 2) : ℂ :=
  if i = 0 then if j = 0 then X.1 else X.2.2
  else if j = 0 then star X.2.2 else X.2.1

noncomputable def reducedB (K : Fin 2 → Fin 2 → Fin 2 → ℂ) (X : Herm2) (b b' : Fin 2) : ℂ :=
  ∑ a, ∑ i, ∑ j, K i a b * hermEntry X i j * star (K j a b')

def doubleColumns (u v : ℂ) (i a b : Fin 2) : ℂ :=
  if i = 0 then (if a = 0 ∧ b = 0 then 1 else 0) else
    (if a = 0 ∧ b = 1 then u else if a = 1 ∧ b = 0 then v else 0)

/-- The normal form is evaluated from the actual partial trace, not merely
declared as a separate map on four real coordinates. -/
theorem reducedB_double_eq (u v : ℂ) (X : Herm2) (i j : Fin 2) :
    reducedB (doubleColumns u v) X i j = hermEntry (doubleRootMap u v X) i j := by
  have hs (x : ℝ) : star (x : ℂ) = (x : ℂ) := Complex.conj_ofReal x
  have hn (z : ℂ) : (Complex.normSq z : ℂ) = star z * z :=
    Complex.normSq_eq_conj_mul_self
  fin_cases i <;> fin_cases j <;>
    norm_num [reducedB,doubleColumns,hermEntry,doubleRootMap,Fin.sum_univ_two,hn,hs,
      Complex.ofReal_add,Complex.ofReal_mul,star_mul,star_star] <;> ring

def productColumns (a b : Fin 2 → Fin 2 → ℂ) (j r s : Fin 2) : ℂ := a j r*b j s

noncomputable def gram (a : Fin 2 → Fin 2 → ℂ) (i j : Fin 2) : ℂ :=
  ∑ r, a i r * star (a j r)

theorem reducedB_product_gram (a b : Fin 2 → Fin 2 → ℂ) (X : Herm2) (s t : Fin 2) :
    reducedB (productColumns a b) X s t =
      ∑ i, ∑ j, b i s * (hermEntry X i j * gram a i j) * star (b j t) := by
  simp only [reducedB,productColumns, gram,Fin.sum_univ_two,star_mul]
  ring

#print axioms reducedB_double_eq
#print axioms reducedB_product_gram


/-- In the coordinate system of a product root, the linear coefficient
of the determinant is the missing bottom-right entry. -/
theorem double_root_companion (a b c d : ℂ) (hd : d = 0)
    (hn : a*d-b*c ≠ 0) :
    b ≠ 0 ∧ c ≠ 0 ∧
      ∀ t : ℂ, (1+t*a)*(t*d)-(t*b)*(t*c) = -(b*c)*t^2 := by
  have hbc : b*c ≠ 0 := by simpa [hd] using hn
  refine ⟨left_ne_zero_of_mul hbc,right_ne_zero_of_mul hbc,?_⟩
  intro t
  rw [hd]
  ring

/-- Two distinct product roots span the projected pair pencil. Any linear
functional zero at both roots is zero on both original coefficient tensors. -/
theorem affine_from_two_roots {V : Type*} [AddCommGroup V] [Module ℂ V]
    {r s : ℂ} {A B : V} (h : r ≠ s)
    (L : V →ₗ[ℂ] ℂ) (h1 : L (A+r • B) = 0) (h2 : L (A+s • B) = 0) :
    L A = 0 ∧ L B = 0 := by
  simp only [map_add,map_smul,smul_eq_mul] at h1 h2
  have hB : (r-s)*L B = 0 := by linear_combination h1-h2
  have hb := (mul_eq_zero.mp hB).resolve_left (sub_ne_zero.mpr h)
  exact ⟨by simpa [hb] using h1,hb⟩

#print axioms double_root_companion
#print axioms affine_from_two_roots



/-- If the next pair is perfectly correlated, tracing its old member
erases the off-diagonal input variation. Thus the reduced map to the
retained member cannot be injective. The indices of K are (new,old,out). -/
theorem aligned_pair_not_injective (K : Fin 2 → Fin 2 → Fin 2 → ℂ)
    (h : ∀ i a b : Fin 2, i ≠ a → K i a b = 0) :
    ¬ Function.Injective (reducedB K) := by
  intro hinj
  have hsame : reducedB K (0,0,0) = reducedB K (0,0,1) := by
    funext b b'
    have h01 (s : Fin 2) : K 0 1 s = 0 := h 0 1 s (by decide)
    have h10 (s : Fin 2) : K 1 0 s = 0 := h 1 0 s (by decide)
    simp [reducedB,hermEntry,Fin.sum_univ_two,h01,h10]
  have e := congrArg (fun x : Herm2 => x.2.2) (hinj hsame)
  exact zero_ne_one e

#print axioms aligned_pair_not_injective


section PhysicalBasis
open Matrix
abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℂ

def factorColumns (b : Fin 2 → Fin 2 → ℂ) : Mat2 := fun s i => b i s

noncomputable def hadamardGram (a : Fin 2 → Fin 2 → ℂ) (X : Herm2) : Mat2 :=
  fun i j => hermEntry X i j * gram a i j

/-- Keep the physical output coordinate; this is the Gram multiplier
followed by congruence in the untraced product-factor basis. -/
theorem reducedB_product_matrix (a b : Fin 2 → Fin 2 → ℂ) (X : Herm2) :
    (reducedB (productColumns a b) X : Mat2) =
      factorColumns b * hadamardGram a X * (factorColumns b)ᴴ := by
  ext s t
  rw [reducedB_product_gram]
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,factorColumns,hadamardGram,
    Fin.sum_univ_two]
  ring

theorem congruence_injective_of_left_inverse (B N : Mat2) (h : N*B = 1) :
    Function.Injective (fun X : Mat2 => B*X*Bᴴ) := by
  intro X Y hxy
  have h' : Bᴴ*Nᴴ = 1 := by
    have hconj := congrArg Matrix.conjTranspose h
    simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_one] using hconj
  have e := congrArg (fun Y : Mat2 => N*Y*Nᴴ) hxy
  have hc (Z : Mat2) : N*(B*Z*Bᴴ)*Nᴴ = Z := by
    calc
      _ = (N*B)*Z*(Bᴴ*Nᴴ) := by simp only [mul_assoc]
      _ = _ := by rw [h,h',one_mul,mul_one]
  change N*(B*X*Bᴴ)*Nᴴ = N*(B*Y*Bᴴ)*Nᴴ at e
  rw [hc X,hc Y] at e
  exact e

theorem reducedB_product_injective_iff (a b : Fin 2 → Fin 2 → ℂ)
    (N : Mat2) (hN : N*factorColumns b = 1)
    (h0 : gram a 0 0 ≠ 0) (h1 : gram a 1 1 ≠ 0) :
    Function.Injective (reducedB (productColumns a b)) ↔ gram a 0 1 ≠ 0 := by
  have hConj : gram a 1 0 = star (gram a 0 1) := by
    simp only [gram,Fin.sum_univ_two,star_add,StarMul.star_mul,star_star]
  constructor
  · intro hi hz
    have hz' : gram a 1 0 = 0 := by simp [hConj,hz]
    have he : hadamardGram a (0,0,0) = hadamardGram a (0,0,1) := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [hadamardGram,hermEntry,hz,hz']
    have hmodel : reducedB (productColumns a b) (0,0,0) =
        reducedB (productColumns a b) (0,0,1) := by
      rw [reducedB_product_matrix,reducedB_product_matrix,he]
    exact zero_ne_one (congrArg (fun x : Herm2 => x.2.2) (hi hmodel))
  · intro hc X Y hxy
    have he : hadamardGram a X = hadamardGram a Y := by
      apply congruence_injective_of_left_inverse (factorColumns b) N hN
      change factorColumns b * hadamardGram a X * (factorColumns b)ᴴ =
        factorColumns b * hadamardGram a Y * (factorColumns b)ᴴ
      rwa [← reducedB_product_matrix,← reducedB_product_matrix]
    have h00 := congrFun (congrFun he 0) 0
    have h11 := congrFun (congrFun he 1) 1
    have h01 := congrFun (congrFun he 0) 1
    have e00 : X.1 = Y.1 := by
      apply Complex.ofReal_injective
      exact mul_right_cancel₀ h0 (by simpa [hadamardGram,hermEntry] using h00)
    have e11 : X.2.1 = Y.2.1 := by
      apply Complex.ofReal_injective
      exact mul_right_cancel₀ h1 (by simpa [hadamardGram,hermEntry] using h11)
    have e01 : X.2.2 = Y.2.2 :=
      mul_right_cancel₀ hc (by simpa [hadamardGram,hermEntry] using h01)
    exact Prod.ext e00 (Prod.ext e11 e01)

#print axioms reducedB_product_injective_iff
end PhysicalBasis


section ExplicitInverse
open Matrix

def minor2 (A : Mat2) : ℂ := A 0 0*A 1 1-A 0 1*A 1 0

noncomputable def invMinor2 (A : Mat2) : Mat2 :=
  fun i j => (if i = 0 then (if j = 0 then A 1 1 else -A 0 1)
    else (if j = 0 then -A 1 0 else A 0 0)) / minor2 A

theorem invMinor2_mul (A : Mat2) (h : minor2 A ≠ 0) : invMinor2 A * A = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply,Fin.sum_univ_two,invMinor2,Matrix.one_apply] <;>
    field_simp [h] <;> (try unfold minor2) <;> ring

theorem mul_invMinor2 (A : Mat2) (h : minor2 A ≠ 0) : A * invMinor2 A = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply,Fin.sum_univ_two,invMinor2,Matrix.one_apply] <;>
    field_simp [h] <;> (try unfold minor2) <;> ring

theorem projected_pair_overlap_iff (a b : Fin 2 → Fin 2 → ℂ)
    (hb : minor2 (factorColumns b) ≠ 0)
    (h0 : gram a 0 0 ≠ 0) (h1 : gram a 1 1 ≠ 0) :
    Function.Injective (reducedB (productColumns a b)) ↔ gram a 0 1 ≠ 0 :=
  reducedB_product_injective_iff a b _ (invMinor2_mul _ hb) h0 h1

#print axioms projected_pair_overlap_iff
end ExplicitInverse


section HermitianRange
open Matrix

theorem gram_adjoint (a : Fin 2 → Fin 2 → ℂ) (i j : Fin 2) :
    star (gram a i j) = gram a j i := by
  simp only [gram,Fin.sum_univ_two,star_add,StarMul.star_mul,star_star]

theorem ofReal_re_of_star_fixed (z : ℂ) (h : star z = z) : (z.re : ℂ) = z := by
  apply Complex.ext
  · simp
  · have hi := congrArg Complex.im h
    change -z.im = z.im at hi
    simp
    linarith

theorem hermEntry_recovers (M : Mat2) (h : Mᴴ = M) :
    hermEntry ((M 0 0).re,(M 1 1).re,M 0 1) = M := by
  have H (i j : Fin 2) : star (M i j) = M j i :=
    congrFun (congrFun h j) i
  funext i j
  fin_cases i <;> fin_cases j <;> norm_num [hermEntry]
  · exact ofReal_re_of_star_fixed _ (H 0 0)
  · exact H 0 1
  · exact ofReal_re_of_star_fixed _ (H 1 1)

theorem gram_packing (a : Fin 2 → Fin 2 → ℂ) (X : Herm2) :
    hadamardGram a X = hermEntry
      (overlapMap (gram a 0 0).re (gram a 1 1).re (gram a 0 1) X) := by
  have h0 := ofReal_re_of_star_fixed _ (gram_adjoint a 0 0)
  have h1 := ofReal_re_of_star_fixed _ (gram_adjoint a 1 1)
  have h10 := gram_adjoint a 0 1
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [hadamardGram,hermEntry,overlapMap,Complex.ofReal_mul,h0,h1,
      ← h10,StarMul.star_mul] <;> ring

/-- The simple-root reduced map reaches every physical Hermitian output. -/
theorem reducedB_product_onto_hermitian (a b : Fin 2 → Fin 2 → ℂ)
    (hb : minor2 (factorColumns b) ≠ 0)
    (h0 : gram a 0 0 ≠ 0) (h1 : gram a 1 1 ≠ 0) (hc : gram a 0 1 ≠ 0)
    (M : Mat2) (hM : Mᴴ = M) :
    ∃ X : Herm2, reducedB (productColumns a b) X = M := by
  let B := factorColumns b
  let N := invMinor2 B
  have h : B*N=1 := mul_invMinor2 B hb
  have h' : Nᴴ*Bᴴ=1 := by
    simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_one] using
      congrArg Matrix.conjTranspose h
  let Z := N*M*Nᴴ
  have hZ : Zᴴ = Z := by
    dsimp [Z]
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose,hM]
    simp only [mul_assoc]
  have r0 : (gram a 0 0).re ≠ 0 := by
    intro hz
    apply h0
    rw [← ofReal_re_of_star_fixed _ (gram_adjoint a 0 0),hz,Complex.ofReal_zero]
  have r1 : (gram a 1 1).re ≠ 0 := by
    intro hz
    apply h1
    rw [← ofReal_re_of_star_fixed _ (gram_adjoint a 1 1),hz,Complex.ofReal_zero]
  obtain ⟨X,hX⟩ := ((overlapMap_bijective_iff _ _ r0 r1 _).mpr hc).surjective
    ((Z 0 0).re,(Z 1 1).re,Z 0 1)
  refine ⟨X,?_⟩
  rw [reducedB_product_matrix,gram_packing,hX,hermEntry_recovers Z hZ]
  change B*Z*Bᴴ=M
  calc
    _ = (B*N)*M*(Nᴴ*Bᴴ) := by dsimp [Z]; simp only [mul_assoc]
    _ = _ := by rw [h,h',one_mul,mul_one]

#print axioms reducedB_product_onto_hermitian
end HermitianRange


section InputBasis
open Matrix

noncomputable def reduceMatrix (K : Fin 2 → Fin 2 → Fin 2 → ℂ) (X : Mat2) : Mat2 :=
  fun b b' => ∑ a, ∑ i, ∑ j, K i a b * X i j * star (K j a b')

noncomputable def changePencil (K : Fin 2 → Fin 2 → Fin 2 → ℂ) (P : Mat2) :
    Fin 2 → Fin 2 → Fin 2 → ℂ :=
  fun j a b => ∑ i, K i a b * P i j

/-- A change of source columns acts by congruence on the actual input
density matrix. This justifies computing ranks after choosing pencil roots. -/
theorem reduceMatrix_changePencil (K : Fin 2 → Fin 2 → Fin 2 → ℂ) (P X : Mat2) :
    reduceMatrix (changePencil K P) X = reduceMatrix K (P*X*Pᴴ) := by
  ext b b'
  simp only [reduceMatrix,changePencil,Fin.sum_univ_two,Matrix.mul_apply,
    Matrix.conjTranspose_apply,star_add,StarMul.star_mul]
  ring

def pencilRootColumns (r s : ℂ) : Mat2 :=
  fun i j => if i=0 then 1 else if j=0 then r else s

theorem pencilRootColumns_invertible (r s : ℂ) (h : r ≠ s) :
    minor2 (pencilRootColumns r s) ≠ 0 := by
  simpa [minor2,pencilRootColumns] using sub_ne_zero.mpr h.symm

theorem pencilRootColumns_eval (K : Fin 2 → Fin 2 → Fin 2 → ℂ) (r s : ℂ) (a b : Fin 2) :
    changePencil K (pencilRootColumns r s) 0 a b = K 0 a b + r*K 1 a b ∧
    changePencil K (pencilRootColumns r s) 1 a b = K 0 a b + s*K 1 a b := by
  constructor <;>
    norm_num [changePencil,pencilRootColumns,Fin.sum_univ_two] <;> ring

#print axioms reduceMatrix_changePencil
#print axioms pencilRootColumns_invertible
end InputBasis


section SourceCoordinates
open Matrix

theorem hermEntry_isHermitian (X : Herm2) : (hermEntry X)ᴴ = hermEntry X := by
  funext i j
  change star (hermEntry X j i) = hermEntry X i j
  fin_cases i <;> fin_cases j <;>
    norm_num [hermEntry]

theorem hermEntry_injective : Function.Injective hermEntry := by
  rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h
  have h0 := congrFun (congrFun h 0) 0
  have h1 := congrFun (congrFun h 1) 1
  have h2 := congrFun (congrFun h 0) 1
  simp [hermEntry] at h0 h1 h2
  subst d
  subst e
  subst f
  rfl

def HermitianInjective (F : Mat2 → Mat2) : Prop :=
  ∀ X Y : Mat2, Xᴴ = X → Yᴴ = Y → F X = F Y → X = Y

theorem hermitianInjective_reduce_iff (K : Fin 2 → Fin 2 → Fin 2 → ℂ) :
    HermitianInjective (reduceMatrix K) ↔ Function.Injective (reducedB K) := by
  constructor
  · intro h X Y hxy
    apply hermEntry_injective
    exact h _ _ (hermEntry_isHermitian X) (hermEntry_isHermitian Y) hxy
  · intro h X Y hX hY hxy
    obtain ⟨U, rfl⟩ : ∃ U, hermEntry U = X := ⟨_, hermEntry_recovers X hX⟩
    obtain ⟨V, rfl⟩ : ∃ V, hermEntry V = Y := ⟨_, hermEntry_recovers Y hY⟩
    exact congrArg hermEntry (h hxy)

theorem congruence_hermitian (P X : Mat2) (hX : Xᴴ = X) :
    (P * X * Pᴴ)ᴴ = P * X * Pᴴ := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hX, mul_assoc]

theorem hermitianInjective_changePencil (K : Fin 2 → Fin 2 → Fin 2 → ℂ)
    (P : Mat2) (hP : minor2 P ≠ 0) :
    HermitianInjective (reduceMatrix (changePencil K P)) ↔
      HermitianInjective (reduceMatrix K) := by
  let N := invMinor2 P
  have hl : N * P = 1 := invMinor2_mul P hP
  have hr : P * N = 1 := mul_invMinor2 P hP
  have hr' : Nᴴ * Pᴴ = 1 := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_one] using
      congrArg Matrix.conjTranspose hr
  have recover (X : Mat2) : P * (N * X * Nᴴ) * Pᴴ = X := by
    calc
      _ = (P * N) * X * (Nᴴ * Pᴴ) := by simp only [mul_assoc]
      _ = X := by rw [hr,hr',one_mul,mul_one]
  constructor
  · intro h X Y hX hY hxy
    have h' : reduceMatrix (changePencil K P) (N * X * Nᴴ) =
        reduceMatrix (changePencil K P) (N * Y * Nᴴ) := by
      simpa only [reduceMatrix_changePencil, recover] using hxy
    have E := h _ _ (congruence_hermitian N X hX) (congruence_hermitian N Y hY) h'
    calc
      X = P * (N * X * Nᴴ) * Pᴴ := (recover X).symm
      _ = P * (N * Y * Nᴴ) * Pᴴ := by rw [E]
      _ = Y := recover Y
  · intro h X Y hX hY hxy
    apply congruence_injective_of_left_inverse P N hl
    exact h _ _ (congruence_hermitian P X hX) (congruence_hermitian P Y hY)
      (by simpa only [reduceMatrix_changePencil] using hxy)

/-- The Gram-overlap test in simple-root coordinates tests the original
physical partial-trace map, not a different map in a chosen basis. -/
theorem reducedB_original_injective_iff_gram (K : Fin 2 → Fin 2 → Fin 2 → ℂ)
    (r s : ℂ) (hrs : r ≠ s) (a b : Fin 2 → Fin 2 → ℂ)
    (hprod : changePencil K (pencilRootColumns r s) = productColumns a b)
    (hb : minor2 (factorColumns b) ≠ 0)
    (h0 : gram a 0 0 ≠ 0) (h1 : gram a 1 1 ≠ 0) :
    Function.Injective (reducedB K) ↔ gram a 0 1 ≠ 0 := by
  rw [← hermitianInjective_reduce_iff,
      ← hermitianInjective_changePencil K _ (pencilRootColumns_invertible r s hrs),
      hermitianInjective_reduce_iff, hprod]
  exact reducedB_product_injective_iff a b _ (invMinor2_mul _ hb) h0 h1

#print axioms reducedB_original_injective_iff_gram
end SourceCoordinates

section BothSides
def swapOutput (K : Fin 2 → Fin 2 → Fin 2 → ℂ) :
    Fin 2 → Fin 2 → Fin 2 → ℂ := fun j a b => K j b a

theorem swapOutput_changePencil (K : Fin 2 → Fin 2 → Fin 2 → ℂ) (P : Mat2) :
    changePencil (swapOutput K) P = swapOutput (changePencil K P) := rfl

theorem swapOutput_productColumns (a b : Fin 2 → Fin 2 → ℂ) :
    swapOutput (productColumns a b) = productColumns b a := by
  funext j i k
  simp only [swapOutput,productColumns,mul_comm]

theorem both_original_reductions_singular_iff (K : Fin 2 → Fin 2 → Fin 2 → ℂ)
    (r s : ℂ) (hrs : r ≠ s) (a b : Fin 2 → Fin 2 → ℂ)
    (hprod : changePencil K (pencilRootColumns r s) = productColumns a b)
    (ha : minor2 (factorColumns a) ≠ 0) (hb : minor2 (factorColumns b) ≠ 0)
    (ha0 : gram a 0 0 ≠ 0) (ha1 : gram a 1 1 ≠ 0)
    (hb0 : gram b 0 0 ≠ 0) (hb1 : gram b 1 1 ≠ 0) :
    (¬ Function.Injective (reducedB K) ∧
     ¬ Function.Injective (reducedB (swapOutput K))) ↔
    (gram a 0 1 = 0 ∧ gram b 0 1 = 0) := by
  have hprod' : changePencil (swapOutput K) (pencilRootColumns r s) = productColumns b a := by
    rw [swapOutput_changePencil, hprod, swapOutput_productColumns]
  rw [reducedB_original_injective_iff_gram K r s hrs a b hprod hb ha0 ha1,
    reducedB_original_injective_iff_gram (swapOutput K) r s hrs b a hprod' ha hb0 hb1]
  push_neg
  rfl

#print axioms both_original_reductions_singular_iff
end BothSides

end SingleCopyGisin.PairPencil

