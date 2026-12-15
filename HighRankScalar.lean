module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic

@[expose] public section

namespace SingleCopyGisin.HighRank

theorem flattened_projection_cancellation (p n : ℝ) (x L : ℂ) (hL : L ≠ 0) :
    let b := (p : ℂ) * x * (n : ℂ) / L
    ((n : ℂ) + star b * b) * ((p : ℂ) * x) -
      b * (L + star b * ((p : ℂ) * x)) = 0 := by
  dsimp only
  calc
    _ = (p : ℂ) * x * (n : ℂ) - ((p : ℂ) * x * (n : ℂ) / L) * L := by ring
    _ = 0 := by rw [div_mul_cancel₀ _ hL, sub_self]

theorem exists_scalar_root (T c γ : ℝ) (K : ℝ → ℝ)
    (hT : 0 ≤ T) (hc : 0 ≤ c) (hγ : 0 ≤ γ)
    (hK : Continuous K) (hK0 : 0 ≤ K 0) (hden : T*c < 1)
    (hend : -T+T^2*c+γ*K T ≤ 0) :
    ∃ t ∈ Set.Icc 0 T, 1-t*c > 0 ∧ -t+t^2*c+γ*K t = 0 := by
  let f : ℝ → ℝ := fun t => -t+t^2*c+γ*K t
  have hcont : Continuous f := by dsimp [f]; fun_prop
  have hz : 0 ∈ Set.Icc (f T) (f 0) := by
    refine ⟨hend, ?_⟩
    simpa [f] using mul_nonneg hγ hK0
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc' hT hcont.continuousOn hz
  refine ⟨t, ht, ?_, he⟩
  have h := (mul_le_mul_of_nonneg_right ht.2 hc).trans_lt hden
  linarith

theorem normalize_remaining_equation (A Lz Lw B : ℂ) (t c : ℝ)
    (hA : A ≠ 0) (hz : Lz ≠ 0) (hw : Lw ≠ 0) (hd : (1 - t*c : ℝ) ≠ 0) :
    let L := Lw * (↑(1-t*c : ℝ) : ℂ)
    (-A * (t : ℂ) * (Lz/Lw) + B/L) * (L/(A*Lz)) =
      (↑(-t+t^2*c : ℝ) : ℂ) + B/(A*Lz) := by
  dsimp only
  have hdC : (↑(1-t*c : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hd
  have step (D : ℂ) (hD : D ≠ 0) :
      (-A * (t : ℂ) * (Lz/Lw) + B/(Lw*D)) * ((Lw*D)/(A*Lz)) =
        -(t : ℂ)*D + B/(A*Lz) := by
    field_simp [hA,hz,hw,hD]
  rw [step _ hdC]
  push_cast
  ring

end SingleCopyGisin.HighRank

#print axioms SingleCopyGisin.HighRank.flattened_projection_cancellation
#print axioms SingleCopyGisin.HighRank.exists_scalar_root

#print axioms SingleCopyGisin.HighRank.normalize_remaining_equation
namespace SingleCopyGisin.HighRank
open Filter

theorem eventually_scalar_root {X : Type*} [TopologicalSpace X] (x₀ : X)
    (c γ : X → ℝ) (K : X → ℝ → ℝ) (T : ℝ)
    (hT : 0 < T) (hc : ContinuousAt c x₀) (hγ : ContinuousAt γ x₀)
    (hKx : ContinuousAt (fun x => K x T) x₀) (hKt : ∀ x, Continuous (K x))
    (hc₀ : ∀ x, 0 ≤ c x) (hγ₀ : ∀ x, 0 ≤ γ x) (hK₀ : ∀ x, 0 ≤ K x 0)
    (hsmall : T*c x₀ < 1) (hzero : γ x₀ = 0) :
    ∀ᶠ x in nhds x₀, ∃ t ∈ Set.Icc 0 T,
      1-t*c x > 0 ∧ -t+t^2*c x+γ x * K x t = 0 := by
  let g (x : X) := -T+T^2*c x+γ x*K x T
  have hcont : ContinuousAt g x₀ := by
    dsimp [g]
    fun_prop
  have hlt : g x₀ < 0 := by
    simp only [g,hzero,zero_mul,add_zero]
    nlinarith [mul_neg_of_pos_of_neg hT (sub_neg.mpr hsmall)]
  have hden : ContinuousAt (fun x => T*c x) x₀ := continuousAt_const.mul hc
  have hsmall' : ∀ᶠ x in nhds x₀, T*c x < 1 :=
    (tendsto_order.mp hden).2 1 hsmall
  have hend : ∀ᶠ x in nhds x₀, g x < 0 :=
    (tendsto_order.mp hcont).2 0 hlt
  filter_upwards [hsmall', hend] with x hs he
  exact exists_scalar_root T (c x) (γ x) (K x) hT.le (hc₀ x) (hγ₀ x) (hKt x) (hK₀ x) hs he.le

end SingleCopyGisin.HighRank
#print axioms SingleCopyGisin.HighRank.eventually_scalar_root
namespace SingleCopyGisin.HighRank

theorem gamma_is_real (p n A K : ℝ) (x L : ℂ) (hA : A ≠ 0) (hL : L ≠ 0) :
    let a := (p : ℂ) * x * (n : ℂ) / L
    (p : ℂ) * star a * ((p : ℂ) * x * (K : ℂ)) / ((A : ℂ) * L) =
      (↑(p^3 * Complex.normSq x * n / (A * Complex.normSq L) * K) : ℂ) := by
  dsimp only
  have hAc : (A : ℂ) ≠ 0 := by exact_mod_cast hA
  have hLs : (starRingEnd ℂ) L ≠ 0 := by
    change star L ≠ 0
    simpa using hL
  simp only [star_div₀, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_pow, Complex.normSq_eq_conj_mul_self]
  field_simp [hAc,hL,hLs]

end SingleCopyGisin.HighRank
#print axioms SingleCopyGisin.HighRank.gamma_is_real
namespace SingleCopyGisin.HighRank

theorem ly_factor (Lz Lw : ℂ) (t : ℝ) (hLw : Lw ≠ 0) :
    let R := Lz/Lw
    Lw - (t : ℂ)*star R*Lz = Lw*(↑(1-t*Complex.normSq R : ℝ) : ℂ) := by
  let R := Lz/Lw
  have h : R * Lw = Lz := div_mul_cancel₀ _ hLw
  change Lw - (t : ℂ)*star R*Lz = _
  push_cast
  rw [Complex.normSq_eq_conj_mul_self]
  conv_lhs => rw [← h]
  change Lw - (t : ℂ)*star R*(R*Lw) = Lw*(1-(t : ℂ)*(star R*R))
  ring

theorem remaining_eq_of_scalar_root (p n A K : ℝ) (x Lz Lw : ℂ) (t : ℝ)
    (hA : A ≠ 0) (hz : Lz ≠ 0) (hw : Lw ≠ 0)
    (hd : 0 < 1 - t*Complex.normSq (Lz/Lw))
    (hroot : -t + t^2*Complex.normSq (Lz/Lw) +
      (p^3 * Complex.normSq x * n/(A*Complex.normSq Lz))*K = 0) :
    let L := Lw - (t : ℂ)*star (Lz/Lw)*Lz
    let a := (p : ℂ)*x*(n : ℂ)/Lz
    let b := (p : ℂ)*x*(K : ℂ)/L
    (-(A : ℂ)*(t : ℂ)*(Lz/Lw) + (p : ℂ)*star a*b = 0) := by
  let D := (↑(1-t*Complex.normSq (Lz/Lw) : ℝ) : ℂ)
  have hAc : (A : ℂ) ≠ 0 := by exact_mod_cast hA
  have hD : D ≠ 0 := by dsimp [D]; exact_mod_cast ne_of_gt hd
  dsimp only
  rw [ly_factor Lz Lw t hw]
  change -(A : ℂ)*(t : ℂ)*(Lz/Lw) +
    (p : ℂ)*star ((p : ℂ)*x*(n : ℂ)/Lz)*((p : ℂ)*x*(K : ℂ)/(Lw*D)) = 0
  rw [← mul_div_assoc ((p : ℂ)*star ((p : ℂ)*x*(n : ℂ)/Lz)) ((p : ℂ)*x*(K : ℂ)) (Lw*D)]
  apply (mul_eq_zero.mp ?_).resolve_right (div_ne_zero (mul_ne_zero hw hD) (mul_ne_zero hAc hz))
  have hh := normalize_remaining_equation (A : ℂ) Lz Lw
    ((p : ℂ)*star ((p : ℂ)*x*(n : ℂ)/Lz)*((p : ℂ)*x*(K : ℂ)))
    t (Complex.normSq (Lz/Lw)) hAc hz hw (ne_of_gt hd)
  dsimp only at hh
  change _ * ((Lw*D)/((A : ℂ)*Lz)) = _
  rw [hh, gamma_is_real p n A K x Lz hA hz, ← Complex.ofReal_add, hroot, Complex.ofReal_zero]

end SingleCopyGisin.HighRank
#print axioms SingleCopyGisin.HighRank.remaining_eq_of_scalar_root
namespace SingleCopyGisin.HighRank
open Filter

abbrev Triple := ℂ × ℂ × ℂ
def e1 : Triple := (0,1,0)

def Lz (q r : ℝ) (x : Triple) : ℂ := (q : ℂ)*x.2.1 + (r : ℂ)*x.2.2
def Lw (q r : ℝ) (x : Triple) : ℂ :=
  (r : ℂ)*((q : ℂ)*x.2.1) - (q : ℂ)*((r : ℂ)*x.2.2)
noncomputable def ratio (q r : ℝ) (x : Triple) : ℂ := Lz q r x / Lw q r x
noncomputable def gamma (p q r : ℝ) (x : Triple) : ℝ :=
  p^3 * Complex.normSq x.1 * 2 / ((q+r) * Complex.normSq (Lz q r x))
noncomputable def tailNorm (q r : ℝ) (R : ℂ) (t : ℝ) : ℝ :=
  Complex.normSq ((r : ℂ)-(t : ℂ)*R) + Complex.normSq (-(q : ℂ)-(t : ℂ)*R)

theorem Lz_continuous (q r : ℝ) : Continuous (Lz q r) := by
  unfold Lz
  fun_prop

theorem Lw_continuous (q r : ℝ) : Continuous (Lw q r) := by
  unfold Lw
  fun_prop

theorem explicit_neighborhood_root (p q r : ℝ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) :
    ∀ᶠ x in nhds e1, Lz q r x ≠ 0 ∧ Lw q r x ≠ 0 ∧ ∃ t : ℝ,
      0 < 1-t*Complex.normSq (ratio q r x) ∧
      -t+t^2*Complex.normSq (ratio q r x)+gamma p q r x * tailNorm q r (ratio q r x) t=0 := by
  have hz0 : Lz q r e1 ≠ 0 := by
    simpa [Lz,e1] using hq.ne'
  have hw0 : Lw q r e1 ≠ 0 := by
    simp [Lw,e1,hq.ne',hr.ne']
  have hz : ∀ᶠ x in nhds e1, Lz q r x ≠ 0 :=
    (Lz_continuous q r).continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hz0)
  have hw : ∀ᶠ x in nhds e1, Lw q r x ≠ 0 :=
    (Lw_continuous q r).continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hw0)
  have hR : ContinuousAt (ratio q r) e1 :=
    (Lz_continuous q r).continuousAt.div (Lw_continuous q r).continuousAt hw0
  have hnorm (f : Triple → ℂ) (h : ContinuousAt f e1) :
      ContinuousAt (fun x => Complex.normSq (f x)) e1 := by
    simp only [← Complex.sq_norm]
    fun_prop
  have hc := hnorm (ratio q r) hR
  have hg : ContinuousAt (gamma p q r) e1 := by
    unfold gamma
    have hf : ContinuousAt (fun x : Triple => Complex.normSq x.1) e1 :=
      hnorm Prod.fst continuousAt_fst
    have hf' := hnorm (Lz q r) (Lz_continuous q r).continuousAt
    exact (continuousAt_const.mul hf |>.mul continuousAt_const).div
      (continuousAt_const.mul hf') (mul_ne_zero (add_pos hq hr).ne'
        (mt Complex.normSq_eq_zero.mp hz0))
  let c := fun x => Complex.normSq (ratio q r x)
  let K := fun x => tailNorm q r (ratio q r x)
  let T := 1/(2*(1+c e1))
  have hc0 : ∀ x, 0 ≤ c x := fun x => Complex.normSq_nonneg _
  have hT : 0 < T := div_pos one_pos (by nlinarith [hc0 e1])
  have hsmall : T*c e1 < 1 := by
    dsimp [T]
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ (by nlinarith [hc0 e1] : 0 < 2*(1+c e1))).mpr
    nlinarith [hc0 e1]
  have hKx : ContinuousAt (fun x => K x T) e1 := by
    simp only [K,tailNorm,← Complex.sq_norm]
    fun_prop
  have hKt : ∀ x, Continuous (K x) := by
    intro x
    change Continuous (fun t : ℝ => tailNorm q r (ratio q r x) t)
    simp only [tailNorm,← Complex.sq_norm]
    fun_prop
  have hγ0 (x : Triple) : 0 ≤ gamma p q r x := by
    unfold gamma
    exact div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hp.le _) (Complex.normSq_nonneg _)) (by norm_num))
      (mul_nonneg (add_nonneg hq.le hr.le) (Complex.normSq_nonneg _))
  have hK0 (x : Triple) : 0 ≤ K x 0 := add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  have hγz : gamma p q r e1 = 0 := by simp [gamma,e1]
  have hroot := eventually_scalar_root e1 c (gamma p q r) K T hT hc hg hKx hKt
    hc0 hγ0 hK0 hsmall hγz
  filter_upwards [hz,hw,hroot] with x hzx hwx hx
  obtain ⟨t,_,hd,he⟩ := hx
  exact ⟨hzx,hwx,t,hd,he⟩

end SingleCopyGisin.HighRank
#print axioms SingleCopyGisin.HighRank.explicit_neighborhood_root
namespace SingleCopyGisin.HighRank
open Filter

noncomputable def diagInner (p q r : ℝ) (u x : Triple) : ℂ :=
  star u.1 * ((p : ℂ) * x.1) + star u.2.1 * ((q : ℂ) * x.2.1) +
    star u.2.2 * ((r : ℂ) * x.2.2)

noncomputable def projectionFlat (p q r : ℝ) (x u : Triple) : ℂ :=
  (↑(Complex.normSq u.1 + Complex.normSq u.2.1 + Complex.normSq u.2.2) : ℂ) *
    ((p : ℂ)*x.1) - u.1 * diagInner p q r u x

theorem projectionFlat_from_tail (p q r : ℝ) (x : Triple) (y₁ y₂ : ℂ) :
    let L := star y₁ * ((q : ℂ)*x.2.1) + star y₂ * ((r : ℂ)*x.2.2)
    L ≠ 0 → projectionFlat p q r x
      ((p : ℂ)*x.1*(↑(Complex.normSq y₁+Complex.normSq y₂) : ℂ)/L,y₁,y₂) = 0 := by
  dsimp only
  intro hL
  have h := flattened_projection_cancellation p (Complex.normSq y₁+Complex.normSq y₂)
    x.1 (star y₁*((q : ℂ)*x.2.1) + star y₂*((r : ℂ)*x.2.2)) hL
  dsimp only at h
  unfold projectionFlat diagInner
  simp only [Complex.ofReal_add, Complex.normSq_eq_conj_mul_self, ← Complex.star_def] at h ⊢
  linear_combination h

theorem explicit_vector_equations (p q r : ℝ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) :
    ∀ᶠ x in nhds e1, ∃ z w : Triple, z ≠ 0 ∧ w ≠ 0 ∧
      projectionFlat p q r x z = 0 ∧ projectionFlat p q r x w = 0 ∧
      diagInner p q r z w = 0 := by
  filter_upwards [explicit_neighborhood_root p q r hp hq hr] with x hx
  obtain ⟨hzx,hwx,t,hd,he⟩ := hx
  let R := ratio q r x
  let y₁ := (r : ℂ)-(t : ℂ)*R
  let y₂ := -(q : ℂ)-(t : ℂ)*R
  let N := Complex.normSq y₁ + Complex.normSq y₂
  let L := Lw q r x - (t : ℂ)*star R*Lz q r x
  have hL : L ≠ 0 := by
    have hD : (↑(1-t*Complex.normSq R : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hd
    change Lw q r x - (t : ℂ)*star (Lz q r x / Lw q r x)*Lz q r x ≠ 0
    rw [ly_factor (Lz q r x) (Lw q r x) t hwx]
    exact mul_ne_zero hwx hD
  let a := (p : ℂ)*x.1*2/Lz q r x
  let b := (p : ℂ)*x.1*(N : ℂ)/L
  let z : Triple := (a,1,1)
  let w : Triple := (b,y₁,y₂)
  have htail : star y₁*((q : ℂ)*x.2.1) + star y₂*((r : ℂ)*x.2.2) = L := by
    simp only [y₁,y₂,L,Lw,Lz,star_sub,star_mul,star_neg,Complex.star_def,Complex.conj_ofReal]
    ring
  have hw0 : w ≠ 0 := by
    intro hh
    have hy₁ : y₁ = 0 := congrArg (fun w : Triple => w.2.1) hh
    have hy₂ : y₂ = 0 := congrArg (fun w : Triple => w.2.2) hh
    have hqr : ((r+q : ℝ) : ℂ) = 0 := by
      have h : y₁-y₂ = 0 := by rw [hy₁,hy₂,sub_zero]
      dsimp [y₁,y₂] at h
      push_cast
      linear_combination h
    exact (add_pos hr hq).ne' (by exact_mod_cast hqr)
  refine ⟨z,w,?_,hw0,?_,?_,?_⟩
  · intro h
    have h1 : (1 : ℂ) = 0 := congrArg (fun w : Triple => w.2.1) h
    exact one_ne_zero h1
  · have h := projectionFlat_from_tail p q r x 1 1
    simp [Lz] at h
    simpa [z,a,Lz,one_add_one_eq_two] using h hzx
  · have h := projectionFlat_from_tail p q r x y₁ y₂
    rw [htail] at h
    exact h hL
  · have h := remaining_eq_of_scalar_root p 2 (q+r) N x.1 (Lz q r x) (Lw q r x) t
      (add_pos hq hr).ne' hzx hwx hd he
    dsimp only at h
    change -((q+r : ℝ) : ℂ)*(t : ℂ)*R + (p : ℂ)*star a*b = 0 at h
    simp only [diagInner,z,w,y₁,y₂,star_one,one_mul,Complex.ofReal_add] at *
    linear_combination h

end SingleCopyGisin.HighRank
#print axioms SingleCopyGisin.HighRank.explicit_vector_equations
namespace SingleCopyGisin.HighRank
open Filter

section Ambient
variable {I : Type*} [Fintype I] [DecidableEq I]

def coords (i₀ i₁ i₂ : I) (x : I → ℂ) : Triple := (x i₀,x i₁,x i₂)
def embed (i₀ i₁ i₂ : I) (u : Triple) (j : I) : ℂ :=
  if j = i₀ then u.1 else if j = i₁ then u.2.1 else if j = i₂ then u.2.2 else 0

theorem coords_embed (i₀ i₁ i₂ : I) (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (u : Triple) : coords i₀ i₁ i₂ (embed i₀ i₁ i₂ u) = u := by
  rcases u with ⟨a,b,c⟩
  simp [coords,embed,h01,h02,h12,Ne.symm h01,Ne.symm h02,Ne.symm h12]

theorem sum_three_support (i₀ i₁ i₂ : I) (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    {R : Type*} [AddCommMonoid R] (f : I → R)
    (hf : ∀ i, i ≠ i₀ → i ≠ i₁ → i ≠ i₂ → f i = 0) :
    (∑ i, f i) = f i₀+f i₁+f i₂ := by
  have hs : ({i₀,i₁,i₂} : Finset I) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hs]
  · simp [h01,h02,h12,add_assoc]
  · intro i _ hi
    apply hf i <;> intro h <;> apply hi <;> simp [h]

noncomputable def ambientDiagInner (p : I → ℝ) (v u : I → ℂ) : ℂ :=
  ∑ i, star (v i) * ((p i : ℂ)*u i)

noncomputable def ambientProjectionFlat (p : I → ℝ) (i₀ : I) (x u : I → ℂ) : ℂ :=
  (↑(∑ i, Complex.normSq (u i)) : ℂ) * ((p i₀ : ℂ)*x i₀) -
    u i₀ * ambientDiagInner p u x

theorem ambient_inner_embed (p : I → ℝ) (i₀ i₁ i₂ : I)
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (u : Triple) (x : I → ℂ) :
    ambientDiagInner p (embed i₀ i₁ i₂ u) x =
      diagInner (p i₀) (p i₁) (p i₂) u (coords i₀ i₁ i₂ x) := by
  unfold ambientDiagInner
  rw [sum_three_support i₀ i₁ i₂ h01 h02 h12]
  · simp [embed,diagInner,coords,Ne.symm h01,Ne.symm h02,Ne.symm h12]
  · intro i hi₀ hi₁ hi₂
    simp [embed,hi₀,hi₁,hi₂]

theorem ambient_flat_embed (p : I → ℝ) (i₀ i₁ i₂ : I)
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (u : Triple) (x : I → ℂ) :
    ambientProjectionFlat p i₀ x (embed i₀ i₁ i₂ u) =
      projectionFlat (p i₀) (p i₁) (p i₂) (coords i₀ i₁ i₂ x) u := by
  unfold ambientProjectionFlat
  rw [ambient_inner_embed p i₀ i₁ i₂ h01 h02 h12]
  rw [sum_three_support i₀ i₁ i₂ h01 h02 h12]
  · simp [embed,projectionFlat,coords,Ne.symm h01,Ne.symm h02,Ne.symm h12]
  · intro i hi₀ hi₁ hi₂
    simp [embed,hi₀,hi₁,hi₂]

theorem arbitrary_dimension_neighborhood (p : I → ℝ) (i₀ i₁ i₂ : I)
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (hp : 0 < p i₀) (hq : 0 < p i₁) (hr : 0 < p i₂) :
    ∀ᶠ x in nhds (embed i₀ i₁ i₂ e1), ∃ z w : I → ℂ, z ≠ 0 ∧ w ≠ 0 ∧
      ambientProjectionFlat p i₀ x z = 0 ∧ ambientProjectionFlat p i₀ x w = 0 ∧
      ambientDiagInner p z w = 0 := by
  have hc : Continuous (coords i₀ i₁ i₂ : (I → ℂ) → Triple) := by
    unfold coords
    exact (continuous_apply i₀).prodMk ((continuous_apply i₁).prodMk (continuous_apply i₂))
  have hlim : Tendsto (coords i₀ i₁ i₂) (nhds (embed i₀ i₁ i₂ e1)) (nhds e1) := by
    have h : ContinuousAt (coords i₀ i₁ i₂) (embed i₀ i₁ i₂ e1) := hc.continuousAt
    change Tendsto _ _ (nhds (coords i₀ i₁ i₂ (embed i₀ i₁ i₂ e1))) at h
    rwa [coords_embed i₀ i₁ i₂ h01 h02 h12] at h
  have hx := hlim.eventually (explicit_vector_equations (p i₀) (p i₁) (p i₂) hp hq hr)
  have hne (u : Triple) (hu : u ≠ 0) : embed i₀ i₁ i₂ u ≠ 0 := by
    intro h
    apply hu
    have hh := congrArg (coords i₀ i₁ i₂) h
    rw [coords_embed i₀ i₁ i₂ h01 h02 h12] at hh
    exact hh
  filter_upwards [hx] with x hx
  obtain ⟨z,w,hz,hw,hzP,hwP,hzw⟩ := hx
  refine ⟨embed i₀ i₁ i₂ z,embed i₀ i₁ i₂ w,hne z hz,hne w hw,?_,?_,?_⟩
  · rw [ambient_flat_embed p i₀ i₁ i₂ h01 h02 h12]; exact hzP
  · rw [ambient_flat_embed p i₀ i₁ i₂ h01 h02 h12]; exact hwP
  · rw [ambient_inner_embed p i₀ i₁ i₂ h01 h02 h12,coords_embed i₀ i₁ i₂ h01 h02 h12]
    exact hzw
end Ambient

end SingleCopyGisin.HighRank
#print axioms SingleCopyGisin.HighRank.arbitrary_dimension_neighborhood
namespace SingleCopyGisin.HighRank

theorem ambient_norm_positive_of_ne_zero {I : Type*} [Fintype I] (u : I → ℂ) (hu : u ≠ 0) :
    0 < ∑ i, Complex.normSq (u i) := by
  classical
  have h : ∃ i, u i ≠ 0 := by
    by_contra! hh
    exact hu (funext hh)
  obtain ⟨i,hi⟩ := h
  have hi' : 0 < Complex.normSq (u i) :=
    lt_of_le_of_ne (Complex.normSq_nonneg _) (Ne.symm (mt Complex.normSq_eq_zero.mp hi))
  exact hi'.trans_le (Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (u j)) (Finset.mem_univ i))

theorem ambient_projection_divided {I : Type*} [Fintype I] (p : I → ℝ) (i₀ : I) (x u : I → ℂ)
    (hu : u ≠ 0) (h : ambientProjectionFlat p i₀ x u = 0) :
    (p i₀ : ℂ)*x i₀ = u i₀ * ambientDiagInner p u x /
      (↑(∑ i, Complex.normSq (u i)) : ℂ) := by
  have hN : (↑(∑ i, Complex.normSq (u i)) : ℂ) ≠ 0 := by
    exact_mod_cast (ambient_norm_positive_of_ne_zero u hu).ne'
  apply (eq_div_iff hN).mpr
  rw [mul_comm]
  exact sub_eq_zero.mp h

end SingleCopyGisin.HighRank
#print axioms SingleCopyGisin.HighRank.ambient_projection_divided
namespace SingleCopyGisin.HighRank
open Filter

/-- Exact neighborhood equations (12)-(13) after expressing ray projectors
without dividing the vectors by their norms. -/
theorem projected_orthogonal_pair_neighborhood {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → ℝ) (i₀ i₁ i₂ : I) (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (hp : 0 < p i₀) (hq : 0 < p i₁) (hr : 0 < p i₂) :
    ∀ᶠ x in nhds (embed i₀ i₁ i₂ e1), ∃ z w : I → ℂ, z ≠ 0 ∧ w ≠ 0 ∧
      (p i₀ : ℂ)*x i₀ = z i₀ * ambientDiagInner p z x / (↑(∑ i, Complex.normSq (z i)) : ℂ) ∧
      (p i₀ : ℂ)*x i₀ = w i₀ * ambientDiagInner p w x / (↑(∑ i, Complex.normSq (w i)) : ℂ) ∧
      ambientDiagInner p z w = 0 := by
  filter_upwards [arbitrary_dimension_neighborhood p i₀ i₁ i₂ h01 h02 h12 hp hq hr] with x hx
  obtain ⟨z,w,hz,hw,hzP,hwP,hzw⟩ := hx
  exact ⟨z,w,hz,hw,ambient_projection_divided p i₀ x z hz hzP,
    ambient_projection_divided p i₀ x w hw hwP,hzw⟩

end SingleCopyGisin.HighRank
#print axioms SingleCopyGisin.HighRank.projected_orthogonal_pair_neighborhood

