module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic

@[expose] public section

namespace SingleCopyGisin

section RankOneFiber

variable {I J : Type*}

def outerProduct (u : I → ℂ) (v : J → ℂ) (i : I) (j : J) : ℂ := u i * v j
def AllMinorsZero (A : I → J → ℂ) : Prop :=
  ∀ i j k l, A i k * A j l - A i l * A j k = 0

def WedgeZero {I : Type*} (u v : I → ℂ) : Prop := ∀ i j, u i * v j - v i * u j = 0

theorem wedge_scalar {I : Type*} (u v : I → ℂ) (hu : u ≠ 0) (h : WedgeZero u v) :
    ∃ c : ℂ, ∀ i, v i = c*u i := by
  classical
  have hi : ∃ i, u i ≠ 0 := by
    by_contra! h'
    exact hu (funext h')
  obtain ⟨i,hi⟩ := hi
  refine ⟨v i/u i, fun j => ?_⟩
  have h' := sub_eq_zero.mp (h i j)
  rw [div_mul_eq_mul_div, eq_div_iff hi]
  exact (mul_comm _ _).trans h'

theorem minors_of_sum_outer {u a : I → ℂ} {v b : J → ℂ}
    (h : AllMinorsZero (fun i j => outerProduct u v i j + outerProduct a b i j)) :
    WedgeZero u a ∨ WedgeZero v b := by
  classical
  by_cases hu : WedgeZero u a
  · exact Or.inl hu
  · right
    unfold WedgeZero at hu
    push_neg at hu
    obtain ⟨i,j,hij⟩ := hu
    intro k l
    have hh := h i j k l
    unfold outerProduct at hh
    have h' : (u i*a j-a i*u j)*(v k*b l-b k*v l) = 0 := by
      linear_combination hh
    exact (mul_eq_zero.mp h').resolve_left hij

theorem factor_of_zero_minors (A : I → J → ℂ) (h : AllMinorsZero A) :
    ∃ u : I → ℂ, ∃ v : J → ℂ, A = outerProduct u v := by
  classical
  by_cases hz : A = 0
  · exact ⟨0,0,hz.trans (by funext i j; simp [outerProduct])⟩
  · have hxy : ∃ i j, A i j ≠ 0 := by
      by_contra! h'
      exact hz (funext fun i => funext fun j => h' i j)
    obtain ⟨i,j,hij⟩ := hxy
    refine ⟨fun k => A k j, fun l => A i l / A i j, ?_⟩
    funext k l
    rw [outerProduct, ← mul_div_assoc, eq_div_iff hij]
    exact sub_eq_zero.mp (h k i l j)

end RankOneFiber
end SingleCopyGisin

#print axioms SingleCopyGisin.wedge_scalar
#print axioms SingleCopyGisin.minors_of_sum_outer
#print axioms SingleCopyGisin.factor_of_zero_minors

namespace SingleCopyGisin

section CommonFactor
variable {I J : Type*}

theorem wedge_symm {U : Type*} {u v : U → ℂ} (h : WedgeZero u v) : WedgeZero v u := by
  intro i j
  linear_combination -(h i j)

theorem outer_ne_zero_factors {u : I → ℂ} {v : J → ℂ} (h : outerProduct u v ≠ 0) :
    u ≠ 0 ∧ v ≠ 0 := by
  constructor
  · rintro rfl
    apply h
    funext i j
    simp [outerProduct]
  · rintro rfl
    apply h
    funext i j
    simp [outerProduct]

/-- A linear family consisting of rank-at-most-one matrices has a common
left factor or a common right factor. Addition closure already suffices. -/
theorem common_factor_of_zero_minors (S : Set (I → J → ℂ))
    (hadd : ∀ A ∈ S, ∀ B ∈ S, (fun i j => A i j + B i j) ∈ S)
    (hmin : ∀ A ∈ S, AllMinorsZero A) :
    (∃ u : I → ℂ, ∀ A ∈ S, ∃ v : J → ℂ, A = outerProduct u v) ∨
    (∃ v : J → ℂ, ∀ A ∈ S, ∃ u : I → ℂ, A = outerProduct u v) := by
  classical
  by_cases h0 : ∀ A ∈ S, A = 0
  · left
    refine ⟨0, fun A hA => ⟨0, ?_⟩⟩
    rw [h0 A hA]
    funext i j
    simp [outerProduct]
  push_neg at h0
  obtain ⟨A,hA,hA0⟩ := h0
  obtain ⟨u,v,rfl⟩ := factor_of_zero_minors A (hmin A hA)
  obtain ⟨hu,hv⟩ := outer_ne_zero_factors hA0
  have relative : ∀ B ∈ S,
      (∃ b : J → ℂ, B = outerProduct u b) ∨ (∃ a : I → ℂ, B = outerProduct a v) := by
    intro B hB
    obtain ⟨a,b,rfl⟩ := factor_of_zero_minors B (hmin B hB)
    rcases minors_of_sum_outer (hmin _ (hadd _ hA _ hB)) with h | h
    · obtain ⟨c,hc⟩ := wedge_scalar u a hu h
      left
      refine ⟨fun j => c*b j, ?_⟩
      funext i j
      simp [outerProduct,hc]
      ring
    · obtain ⟨c,hc⟩ := wedge_scalar v b hv h
      right
      refine ⟨fun i => c*a i, ?_⟩
      funext i j
      simp [outerProduct,hc]
      ring
  by_cases hLeft : ∀ B ∈ S, ∃ b : J → ℂ, B = outerProduct u b
  · exact Or.inl ⟨u,hLeft⟩
  right
  refine ⟨v, ?_⟩
  push_neg at hLeft
  obtain ⟨C,hC,hnC⟩ := hLeft
  have hcRight : ∃ a : I → ℂ, C = outerProduct a v := (relative C hC).resolve_left
    (fun ⟨b,hb⟩ => hnC b hb)
  obtain ⟨a,rfl⟩ := hcRight
  intro B hB
  by_contra! hnB
  obtain ⟨b,rfl⟩ := (relative B hB).resolve_right (fun ⟨w,hw⟩ => hnB w hw)
  rcases minors_of_sum_outer (hmin _ (hadd _ hC _ hB)) with h | h
  · obtain ⟨c,hc⟩ := wedge_scalar u a hu (wedge_symm h)
    apply hnC (fun j => c*v j)
    funext i j
    simp [outerProduct,hc]
    ring
  · obtain ⟨c,hc⟩ := wedge_scalar v b hv h
    apply hnB (fun i => c*u i)
    funext i j
    simp [outerProduct,hc]
    ring

end CommonFactor
end SingleCopyGisin
#print axioms SingleCopyGisin.common_factor_of_zero_minors

namespace SingleCopyGisin
section Contraction
variable {K I J : Type*} [Fintype K]

noncomputable def contractSlices (A : K → I → J → ℂ) (f : K → ℂ) (i : I) (j : J) : ℂ :=
  ∑ k, f k * A k i j

/-- If every contraction on a fixed party is product across the remaining
cut, then the original tensor separates one side of that cut. -/
theorem contraction_common_factor (A : K → I → J → ℂ)
    (h : ∀ f, AllMinorsZero (contractSlices A f)) :
    (∃ u : I → ℂ, ∃ V : K → J → ℂ, ∀ k i j, A k i j = u i * V k j) ∨
    (∃ v : J → ℂ, ∃ U : K → I → ℂ, ∀ k i j, A k i j = U k i * v j) := by
  classical
  let S := Set.range (contractSlices A)
  have hadd : ∀ B ∈ S, ∀ C ∈ S, (fun i j => B i j+C i j) ∈ S := by
    rintro _ ⟨f,rfl⟩ _ ⟨g,rfl⟩
    refine ⟨fun k => f k+g k, ?_⟩
    funext i j
    simp [contractSlices,add_mul,Finset.sum_add_distrib]
  have hmin : ∀ B ∈ S, AllMinorsZero B := by
    rintro _ ⟨f,rfl⟩
    exact h f
  have hin (k : K) : A k ∈ S := by
    refine ⟨fun l => if l = k then 1 else 0, ?_⟩
    funext i j
    simp [contractSlices,ite_mul]
  rcases common_factor_of_zero_minors S hadd hmin with ⟨u,hh⟩ | ⟨v,hh⟩
  · left
    choose V hV using fun k => hh (A k) (hin k)
    exact ⟨u,V,fun k i j => congrFun (congrFun (hV k) i) j⟩
  · right
    choose U hU using fun k => hh (A k) (hin k)
    exact ⟨v,U,fun k i j => congrFun (congrFun (hU k) i) j⟩

theorem exists_entangled_contraction (A : K → I → J → ℂ)
    (hleft : ¬ ∃ u : I → ℂ, ∃ V : K → J → ℂ, ∀ k i j, A k i j = u i * V k j)
    (hright : ¬ ∃ v : J → ℂ, ∃ U : K → I → ℂ, ∀ k i j, A k i j = U k i * v j) :
    ∃ f, ¬ AllMinorsZero (contractSlices A f) := by
  by_contra! hh
  exact (contraction_common_factor A hh).elim hleft hright

end Contraction
end SingleCopyGisin

#print axioms SingleCopyGisin.contraction_common_factor
#print axioms SingleCopyGisin.exists_entangled_contraction

namespace SingleCopyGisin
open Filter

section Density
variable {K : Type*} [Fintype K]

theorem dense_nonzero_of_quadratic_line (f : (K → ℂ) → ℂ) (v : K → ℂ) (c : ℂ)
    (hc : c ≠ 0)
    (hline : ∀ x : K → ℂ, ∃ a b : ℂ, ∀ t : ℝ, f (fun k => x k + (t : ℂ)*v k) =
      a+b*(t : ℂ)+c*(t : ℂ)^2) :
    Dense {x | f x ≠ 0} := by
  classical
  intro x
  rw [mem_closure_iff_frequently]
  by_contra! hx
  have hz : ∀ᶠ y in nhds x, f y = 0 := by simpa using hx
  obtain ⟨a,b,hp⟩ := hline x
  let y (j : ℝ) (t : ℝ) (k : K) := x k + ((j*t : ℝ) : ℂ)*v k
  have ht (j : ℝ) : Tendsto (y j) (nhds 0) (nhds x) := by
    have hcont : Continuous (y j) := by
      apply continuous_pi
      intro k
      dsimp [y]
      fun_prop
    have hc' : y j 0 = x := by funext k; simp [y]
    rw [← hc']
    exact hcont.continuousAt
  have hh (j : ℝ) : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), f (y j t) = 0 :=
    ((ht j).eventually hz).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < t :=
    self_mem_nhdsWithin
  have hAll : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      0 < t ∧ f (y 1 t) = 0 ∧ f (y 2 t) = 0 ∧ f (y 3 t) = 0 := by
    filter_upwards [hpos,hh 1,hh 2,hh 3] with t h0 h1 h2 h3
    exact ⟨h0,h1,h2,h3⟩
  obtain ⟨t,h0,h1,h2,h3⟩ := hAll.exists
  have g1 := (hp (1*t)).symm.trans h1
  have g2 := (hp (2*t)).symm.trans h2
  have g3 := (hp (3*t)).symm.trans h3
  push_cast at g1 g2 g3
  have hct : (2 : ℂ)*c*(t : ℂ)^2 = 0 := by
    linear_combination g3 - 2*g2 + g1
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  exact (mul_ne_zero (mul_ne_zero (by norm_num) hc) (pow_ne_zero 2 htC)) hct

end Density
end SingleCopyGisin

#print axioms SingleCopyGisin.dense_nonzero_of_quadratic_line

namespace SingleCopyGisin
section DenseContraction
variable {K I J : Type*} [Fintype K]

theorem contract_line (A : K → I → J → ℂ) (x v : K → ℂ) (t : ℂ) (i : I) (j : J) :
    contractSlices A (fun k => x k+t*v k) i j = contractSlices A x i j + t*contractSlices A v i j := by
  simp [contractSlices,add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]

theorem dense_entangled_contractions (A : K → I → J → ℂ)
    (hleft : ¬ ∃ u : I → ℂ, ∃ V : K → J → ℂ, ∀ k i j, A k i j = u i * V k j)
    (hright : ¬ ∃ v : J → ℂ, ∃ U : K → I → ℂ, ∀ k i j, A k i j = U k i * v j) :
    Dense {x | ¬ AllMinorsZero (contractSlices A x)} := by
  obtain ⟨v,hv⟩ := exists_entangled_contraction A hleft hright
  unfold AllMinorsZero at hv
  push_neg at hv
  obtain ⟨i,j,k,l,hh⟩ := hv
  let f (x : K → ℂ) := contractSlices A x i k * contractSlices A x j l -
    contractSlices A x i l * contractSlices A x j k
  have hd : Dense {x | f x ≠ 0} := by
    apply dense_nonzero_of_quadratic_line f v (f v) hh
    intro x
    let X := contractSlices A x
    let V := contractSlices A v
    refine ⟨f x, X i k*V j l + V i k*X j l - X i l*V j k - V i l*X j k, ?_⟩
    intro t
    simp only [f,X,V,contract_line]
    ring
  have hsub : {x : K → ℂ | f x ≠ 0} ⊆ {x | ¬ AllMinorsZero (contractSlices A x)} := by
    intro x hx hall
    exact (show f x ≠ 0 from hx) (hall i j k l)
  exact hd.mono hsub

theorem isOpen_entangled_contractions (A : K → I → J → ℂ) :
    IsOpen {x | ¬ AllMinorsZero (contractSlices A x)} := by
  have H (i j : I) (k l : J) :
      IsOpen {x : K → ℂ | contractSlices A x i k * contractSlices A x j l -
        contractSlices A x i l * contractSlices A x j k ≠ 0} := by
    apply isOpen_compl_iff.mpr
    apply isClosed_eq _ continuous_const
    unfold contractSlices
    fun_prop
  have hEq : {x | ¬ AllMinorsZero (contractSlices A x)} = ⋃ i, ⋃ j, ⋃ k, ⋃ l,
      {x : K → ℂ | contractSlices A x i k * contractSlices A x j l -
        contractSlices A x i l * contractSlices A x j k ≠ 0} := by
    classical
    ext x
    simp only [Set.mem_setOf_eq,Set.mem_iUnion,AllMinorsZero]
    push_neg
    rfl
  rw [hEq]
  exact isOpen_iUnion fun i => isOpen_iUnion fun j => isOpen_iUnion fun k => isOpen_iUnion (H i j k)

end DenseContraction
end SingleCopyGisin

#print axioms SingleCopyGisin.dense_entangled_contractions
#print axioms SingleCopyGisin.isOpen_entangled_contractions

namespace SingleCopyGisin

theorem finite_open_dense_intersection {X C : Type*} [TopologicalSpace X] [DecidableEq C]
    (s : C → Set X) (hs : ∀ i, IsOpen (s i) ∧ Dense (s i)) (P : Finset C) :
    IsOpen {x | ∀ i ∈ P, x ∈ s i} ∧ Dense {x | ∀ i ∈ P, x ∈ s i} := by
  induction P using Finset.induction_on with
  | empty =>
    simp
  | @insert i P hi ih =>
    have H : {x | ∀ j ∈ insert i P, x ∈ s j} =
        s i ∩ {x | ∀ j ∈ P, x ∈ s j} := by
      ext x
      simp only [Set.mem_setOf_eq,Set.mem_inter_iff,Finset.mem_insert]
      constructor
      · intro h
        exact ⟨h i (Or.inl rfl),fun j hj => h j (Or.inr hj)⟩
      · rintro ⟨h,hrest⟩ j (rfl | hj)
        · exact h
        · exact hrest j hj
    rw [H]
    exact ⟨(hs i).1.inter ih.1,(hs i).2.inter_of_isOpen_left ih.2 (hs i).1⟩

theorem generic_contraction_for_all_cuts {K C : Type*} [Fintype K] [Fintype C]
    (I J : C → Type*) (A : (c : C) → K → I c → J c → ℂ)
    (hleft : ∀ c, ¬ ∃ u : I c → ℂ, ∃ V : K → J c → ℂ, ∀ k i j, A c k i j = u i * V k j)
    (hright : ∀ c, ¬ ∃ v : J c → ℂ, ∃ U : K → I c → ℂ, ∀ k i j, A c k i j = U k i * v j) :
    IsOpen {x | ∀ c, ¬ AllMinorsZero (contractSlices (A c) x)} ∧
      Dense {x | ∀ c, ¬ AllMinorsZero (contractSlices (A c) x)} := by
  classical
  let s (c : C) := {x | ¬ AllMinorsZero (contractSlices (A c) x)}
  simpa [s] using finite_open_dense_intersection s
    (fun c => ⟨isOpen_entangled_contractions (A c), dense_entangled_contractions (A c) (hleft c) (hright c)⟩)
    (Finset.univ : Finset C)

end SingleCopyGisin
#print axioms SingleCopyGisin.generic_contraction_for_all_cuts

