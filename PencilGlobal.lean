module

public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.Tactic

@[expose] public section

namespace SingleCopyGisin.PairPencil
open scoped BigOperators
open Filter

/-- A multilinear function vanishing on a nonempty product of open patches
is identically zero. One coordinate is extended at a time, using linearity,
rather than an identity theorem for several complex variables. -/
theorem multilinear_zero_from_open_box
    {I : Type*} [Fintype I] [DecidableEq I] {E : I → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]
    (F : MultilinearMap ℂ E ℂ) (U : ∀ i, Set (E i))
    (hU : ∀ i, IsOpen (U i)) (x₀ : ∀ i, E i) (hx₀ : ∀ i, x₀ i ∈ U i)
    (h0 : ∀ x : ∀ i, E i, (∀ i, x i ∈ U i) → F x = 0) :
    ∀ x, F x = 0 := by
  have h (S : Finset I) : ∀ x : ∀ i, E i, (∀ i ∉ S, x i ∈ U i) → F x = 0 := by
    induction S using Finset.induction_on with
    | empty =>
      intro x hx
      exact h0 x (fun i => hx i (by simp))
    | @insert i S hi ih =>
      intro x hx
      have hupdate (y : E i) (hy : y ∈ U i) :
          F (Function.update x i y) = 0 := by
        apply ih
        intro j hj
        by_cases e : j = i
        · subst j
          simpa only [Function.update_self] using hy
        · rw [Function.update_of_ne e]
          exact hx j (by simpa [e] using hj)
      obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp (hU i) (x₀ i) (hx₀ i)
      let t : ℝ := ε/(‖x i‖+1)
      have ht : 0 < t := div_pos hε (by positivity)
      have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
      have hδ : t*‖x i‖ < ε := by
        have he : t*(‖x i‖+1)=ε :=
          div_mul_cancel₀ _ (show (‖x i‖+1 : ℝ) ≠ 0 by positivity)
        linarith
      have hnext : x₀ i+(t:ℂ) • x i ∈ U i := by
        apply hball
        rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,
          Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
        exact hδ
      have hA := hupdate (x₀ i) (hx₀ i)
      have hB := hupdate (x₀ i+(t:ℂ) • x i) hnext
      rw [F.map_update_add, F.map_update_smul, hA, Function.update_eq_self, zero_add] at hB
      exact (smul_eq_zero.mp hB).resolve_left ht0
  exact fun x => h Finset.univ x (by simp)

#print axioms multilinear_zero_from_open_box

theorem multilinear_zero_from_open
    {I : Type*} [Fintype I] [DecidableEq I] {E : I → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]
    (F : MultilinearMap ℂ E ℂ) (U : Set (∀ i, E i)) (hU : IsOpen U)
    (x₀ : ∀ i, E i) (hx₀ : x₀ ∈ U)
    (h0 : ∀ x ∈ U, F x = 0) : ∀ x, F x = 0 := by
  obtain ⟨ε,hε,hB⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  apply multilinear_zero_from_open_box F (fun i => Metric.ball (x₀ i) ε)
    (fun _ => Metric.isOpen_ball) x₀ (fun _ => Metric.mem_ball_self hε)
  intro x hx
  apply h0 x (hB ?_)
  rw [ball_pi _ hε]
  simp [Set.mem_pi,hx]

/-- Contract an actual tensor coefficient array against the unnormalized
bras on the other parties. The pair's two local outcomes are fixed in ψ. -/
noncomputable def outsideContraction {I : Type*} [Fintype I] [DecidableEq I] {D : I → Type*}
    [∀ i, Fintype (D i)] (ψ : ((i : I) → D i) → ℂ) :
    MultilinearMap ℂ (fun i => D i → ℂ) ℂ :=
  ∑ t, ψ t • ((MultilinearMap.mkPiAlgebra ℂ I ℂ).compLinearMap
    (fun i => LinearMap.proj (t i)))

theorem outsideContraction_eval {I : Type*} [Fintype I] [DecidableEq I] {D : I → Type*}
    [∀ i, Fintype (D i)] (ψ : ((i : I) → D i) → ℂ) (v : (i : I) → D i → ℂ) :
    outsideContraction ψ v = ∑ t, ψ t * ∏ i, v i (t i) := by
  classical
  simp [outsideContraction,MultilinearMap.sum_apply,MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply,smul_eq_mul]

theorem outsideContraction_coordinate {I : Type*} [Fintype I] [DecidableEq I] {D : I → Type*}
    [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    (ψ : ((i : I) → D i) → ℂ) (t : (i : I) → D i) :
    outsideContraction ψ (fun i z => if z = t i then 1 else 0) = ψ t := by
  classical
  rw [outsideContraction_eval,Finset.sum_eq_single t]
  · simp
  · intro u _ hne
    have h : ∃ i, u i ≠ t i := by
      by_contra! hh
      exact hne (funext hh)
    obtain ⟨i,hi⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi),mul_zero]
  · simp

/-- If a fixed disagreement entry vanishes on any open patch of
unnormalized outside bras, then that entry is absent in the original tensor. -/
theorem disagreement_absent_globally {I : Type*} [Fintype I] [DecidableEq I]
    {D : I → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    (ψ : ((i : I) → D i) → ℂ) (U : Set ((i : I) → D i → ℂ))
    (hU : IsOpen U) (hN : U.Nonempty)
    (hzero : ∀ x ∈ U, (∑ t, ψ t * ∏ i, x i (t i)) = 0)
    (t : (i : I) → D i) : ψ t = 0 := by
  obtain ⟨x₀,hx₀⟩ := hN
  rw [← outsideContraction_coordinate ψ t]
  apply multilinear_zero_from_open (outsideContraction ψ) U hU x₀ hx₀
  intro x hx
  rw [outsideContraction_eval]
  exact hzero x hx

#print axioms disagreement_absent_globally


theorem fixed_pair_agreement_from_open
    {I : Type*} [Fintype I] [DecidableEq I] {D : I → Type*}
    [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    (ψ : Fin 2 → Fin 2 → ((i : I) → D i) → ℂ)
    (U : Set ((i : I) → D i → ℂ)) (hU : IsOpen U) (hN : U.Nonempty)
    (h : ∀ x ∈ U, ∀ a b : Fin 2, a ≠ b → (∑ t, ψ a b t * ∏ i, x i (t i)) = 0) :
    ∃ R : Fin 2 → ((i : I) → D i) → ℂ,
      ∀ a b t, ψ a b t = if a = b then R a t else 0 := by
  refine ⟨fun a => ψ a a, ?_⟩
  intro a b t
  by_cases hab : a = b
  · subst b
    simp
  · rw [if_neg hab]
    exact disagreement_absent_globally (ψ a b) U hU hN
      (fun x hx => h x hx a b hab) t

#print axioms fixed_pair_agreement_from_open


noncomputable def normalizeBras {I : Type*} {E : I → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]
    (z : ∀ i, E i) (i : I) : E i := (↑(‖z i‖⁻¹) : ℂ) • z i

theorem multilinear_zero_from_normalized_patch
    {I : Type*} [Fintype I] [DecidableEq I] {E : I → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]
    (F : MultilinearMap ℂ E ℂ) (U : Set (∀ i, E i)) (hU : IsOpen U)
    (x₀ : ∀ i, E i) (hx₀ : x₀ ∈ U) (hx : ∀ i, ‖x₀ i‖ = 1)
    (h0 : ∀ x ∈ U, (∀ i, ‖x i‖ = 1) → F x = 0) :
    ∀ x, F x = 0 := by
  classical
  let V : Set (∀ i, E i) := {z | ∀ i, z i ≠ 0}
  have hV : IsOpen V := by
    have he : V = ⋂ i, {z : (∀ i, E i) | z i ≠ 0} := by ext z; simp [V]
    rw [he]
    apply isOpen_iInter_of_finite
    intro i
    exact (isClosed_eq (continuous_apply i) continuous_const).isOpen_compl
  have hcon (z : ∀ i, E i) (hz : z ∈ V) : ContinuousAt (normalizeBras (E := E)) z := by
    apply continuousAt_pi.mpr
    intro i
    have ha : ContinuousAt (fun w : ∀ i, E i => w i) z := (continuous_apply i).continuousAt
    have hb := ha.norm.inv₀ (norm_ne_zero_iff.mpr (hz i))
    exact (Complex.continuous_ofReal.continuousAt.comp hb).smul ha
  let W := V ∩ normalizeBras ⁻¹' U
  have hW : IsOpen W := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    exact inter_mem (hV.mem_nhds hz.1) ((hcon z hz.1).preimage_mem_nhds (hU.mem_nhds hz.2))
  have hnorm₀ : normalizeBras x₀ = x₀ := by
    funext i
    simp [normalizeBras,hx i]
  have hxW : x₀ ∈ W := by
    refine ⟨?_,?_⟩
    · intro i
      exact norm_ne_zero_iff.mp (by rw [hx i]; norm_num)
    · change normalizeBras x₀ ∈ U
      rw [hnorm₀]
      exact hx₀
  apply multilinear_zero_from_open F W hW x₀ hxW
  intro z hz
  have hn (i : I) : 0 < ‖z i‖ := norm_pos_iff.mpr (hz.1 i)
  have hunit (i : I) : ‖normalizeBras z i‖ = 1 := by
    simp only [normalizeBras,norm_smul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (hn i))]
    exact inv_mul_cancel₀ (hn i).ne'
  have hval := h0 _ hz.2 hunit
  change F (fun i => (↑(‖z i‖⁻¹) : ℂ) • z i) = 0 at hval
  rw [F.map_smul_univ,smul_eq_mul] at hval
  refine (mul_eq_zero.mp hval).resolve_left (Finset.prod_ne_zero_iff.mpr ?_)
  intro i _
  exact_mod_cast inv_ne_zero (hn i).ne'

#print axioms multilinear_zero_from_normalized_patch


theorem fixed_pair_agreement_from_normalized_bras
    {I : Type*} [Fintype I] [DecidableEq I] {D : I → Type*}
    [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    (ψ : Fin 2 → Fin 2 → ((i : I) → D i) → ℂ)
    (U : Set ((i : I) → D i → ℂ)) (hU : IsOpen U)
    (x₀ : (i : I) → D i → ℂ) (hx₀ : x₀ ∈ U) (hx : ∀ i, ‖x₀ i‖ = 1)
    (h : ∀ x ∈ U, (∀ i, ‖x i‖ = 1) → ∀ a b : Fin 2, a ≠ b →
      (∑ t, ψ a b t * ∏ i, x i (t i)) = 0) :
    ∃ R : Fin 2 → ((i : I) → D i) → ℂ,
      ∀ a b t, ψ a b t = if a = b then R a t else 0 := by
  refine ⟨fun a => ψ a a, ?_⟩
  intro a b t
  by_cases hab : a = b
  · subst b
    simp
  · rw [if_neg hab, ← outsideContraction_coordinate (ψ a b) t]
    apply multilinear_zero_from_normalized_patch (outsideContraction (ψ a b)) U hU x₀ hx₀ hx
    intro x hmem hnorm
    rw [outsideContraction_eval]
    exact h x hmem hnorm a b hab

#print axioms fixed_pair_agreement_from_normalized_bras

end SingleCopyGisin.PairPencil

