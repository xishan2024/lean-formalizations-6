module

public import SvetlichnyGME
public import Mathlib.Analysis.Matrix.Order

@[expose] public section

namespace SingleCopyGisin.Svetlichny

open scoped BigOperators Topology
open Filter
noncomputable section

variable {n : ℕ} {d : Fin n → ℕ}

theorem minor_exists (V : Encoder d) : ∃ z w, det V.row z w ≠ 0 := by
  have h0 : ∑ z, ‖V.row z 0‖ ^ 2 ≠ 0 := by rw [V.norm_col]; norm_num
  obtain ⟨z,_,hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
  have h : (∑ w, star (V.row w 1) * det V.row z w) = V.row z 0 := by
    calc
      _ = ∑ w, (V.row z 0 * (star (V.row w 1) * V.row w 1) -
          V.row z 1 * (star (V.row w 1) * V.row w 0)) := by
        apply Finset.sum_congr rfl
        intro w _
        unfold det
        ring
      _ = _ := by
        simp only [Finset.sum_sub_distrib,← Finset.mul_sum,V.complete]
        simp
  have hn : V.row z 0 ≠ 0 := by intro e; apply hz; simp [e]
  obtain ⟨w,_,hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h ▸ hn : (∑ w,
    star (V.row w 1) * det V.row z w) ≠ 0)
  exact ⟨z,w,right_ne_zero_of_mul hw⟩

def rotate (V : Encoder d) (i j : Word d) (t : ℝ) (z : Word d) (k : Fin 2) : ℂ :=
  if z = i then Real.cos t * V.row i k + Real.sin t * V.row j k
  else if z = j then Real.cos t * V.row j k - Real.sin t * V.row i k
  else V.row z k

theorem rotate_zero (V : Encoder d) (i j : Word d) : rotate V i j 0 = V.row := by
  funext z k
  by_cases hi : z = i <;> by_cases hj : z = j <;> simp [rotate,hi,hj]
  grind

theorem rotate_continuous (V : Encoder d) (i j : Word d) : Continuous (rotate V i j) := by
  refine continuous_pi fun z => continuous_pi fun k => ?_
  by_cases hi : z = i
  · simp only [rotate,hi,ite_true]; fun_prop
  · simp only [rotate,ite_eq_right hi]
    by_cases hj : z = j <;> simp only [hj,ite_true,ite_false] <;> fun_prop

theorem sum_pair {I : Type} [Fintype I] {i j : I} (hij : i ≠ j)
    (f g : I → ℂ) (he : ∀ z, z ≠ i → z ≠ j → f z = g z)
    (hp : f i + f j = g i + g j) : ∑ z, f z = ∑ z, g z := by
  classical
  have e (h : I → ℂ) : ∑ z, h z = h i + h j + ∑ z ∈ (Finset.univ.erase i).erase j, h z := by
    rw [add_assoc,Finset.add_sum_erase _ _ (by simp [hij.symm]),Finset.add_sum_erase _ _ (by simp)]
  rw [e f,e g,hp]
  congr 1
  exact Finset.sum_congr rfl fun z hz =>
    he z (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hz)) (Finset.ne_of_mem_erase hz)

def turned (V : Encoder d) (i j : Word d) (hij : i ≠ j) (t : ℝ) : Encoder d where
  row := rotate V i j t
  complete k l := by
    refine Eq.trans (sum_pair hij _ (fun z => star (V.row z k) * V.row z l) ?_ ?_) (V.complete k l)
    · intro z hi hj
      simp only [rotate,hi,hj,ite_false]
    · have hc : (Real.cos t : ℂ)^2 + (Real.sin t : ℂ)^2 = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq t
      simp only [rotate,ite_true,ite_eq_right hij.symm,star_add,star_sub,star_mul,
        Complex.star_def,Complex.conj_ofReal]
      linear_combination (starRingEnd ℂ (V.row i k) * V.row i l + starRingEnd ℂ (V.row j k) * V.row j l) * hc

theorem open_minor (z w : Word d) :
    IsOpen {R : Word d → Fin 2 → ℂ | det R z w ≠ 0} :=
  isOpen_ne_fun (by unfold det; fun_prop) continuous_const

theorem add_minor (U : Set (Word d → Fin 2 → ℂ)) (hU : IsOpen U)
    (V : Encoder d) (hV : V.row ∈ U) (z j i : Word d)
    (hj : det V.row z j ≠ 0) (hi : i ≠ z) :
    ∃ W : Encoder d, W.row ∈ U ∧ det W.row z i ≠ 0 := by
  by_cases he : det V.row z i ≠ 0
  · exact ⟨V,hV,he⟩
  have e := not_not.mp he
  have hij : i ≠ j := by rintro rfl; contradiction
  have hzj : z ≠ j := by rintro rfl; apply hj; simp [det,mul_comm]
  have hu : ∀ᶠ t in 𝓝[>] (0:ℝ), rotate V i j t ∈ U := by
    apply Eventually.filter_mono nhdsWithin_le_nhds
    exact (rotate_continuous V i j).continuousAt (hU.mem_nhds (by rwa [rotate_zero]))
  have hp : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have hl : ∀ᶠ t in 𝓝[>] (0:ℝ), t < Real.pi :=
    (gt_mem_nhds Real.pi_pos : ∀ᶠ t in 𝓝 (0:ℝ), t < Real.pi).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ht,htp,htl⟩ := (hu.and (hp.and hl)).exists
  refine ⟨turned V i j hij t,ht,?_⟩
  have h : det (rotate V i j t) z i =
      Real.cos t * det V.row z i + Real.sin t * det V.row z j := by
    simp only [det,rotate,ite_eq_right hi.symm,ite_eq_right hzj,ite_true]
    ring
  change det (rotate V i j t) z i ≠ 0
  rw [h,e,mul_zero,zero_add]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi htp htl).ne') hj

theorem dense_anchor (U : Set (Word d → Fin 2 → ℂ)) (hU : IsOpen U)
    (V : Encoder d) (hV : V.row ∈ U) : ∃ W : Encoder d, W.row ∈ U ∧
      ∃ z, ∀ w, w ≠ z → det W.row z w ≠ 0 := by
  obtain ⟨z,j,hj⟩ := minor_exists V
  have H (s : Finset (Word d)) : ∃ W : Encoder d, W.row ∈ U ∧ det W.row z j ≠ 0 ∧
      ∀ w ∈ s, w ≠ z → det W.row z w ≠ 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨V,hV,hj,by simp⟩
    | @insert w s _ ih =>
      obtain ⟨A,hA,ha,hs⟩ := ih
      by_cases hw : w = z
      · exact ⟨A,hA,ha,by simpa [hw] using hs⟩
      let O := U ∩ {R | det R z j ≠ 0} ∩ ⋂ v ∈ s.erase z, {R | det R z v ≠ 0}
      have ho : IsOpen O := (hU.inter (open_minor z j)).inter
        (isOpen_biInter_finset fun v _ => open_minor z v)
      have hAO : A.row ∈ O := ⟨⟨hA,ha⟩,Set.mem_iInter₂.mpr
        (fun v hv => hs v (Finset.mem_of_mem_erase hv) (Finset.ne_of_mem_erase hv))⟩
      obtain ⟨B,⟨⟨hb,hj'⟩,hb'⟩,hw'⟩ := add_minor O ho A hAO z j w ha hw
      refine ⟨B,hb,hj',?_⟩
      intro v hv hne
      rcases Finset.mem_insert.mp hv with rfl|hv
      · exact hw'
      exact Set.mem_iInter₂.mp hb' v (Finset.mem_erase.mpr ⟨hne,hv⟩)
  obtain ⟨W,hW,_,hw⟩ := H Finset.univ
  exact ⟨W,hW,z,fun w => hw w (Finset.mem_univ w)⟩

theorem dense_genuine (hd : ∀ i, 2 ≤ d i) (U : Set (Word d → Fin 2 → ℂ)) (hU : IsOpen U)
    (V : Encoder d) (hV : V.row ∈ U) : ∃ W : Encoder d, W.row ∈ U ∧ Genuine (encoded W) := by
  obtain ⟨W,hW,z,hw⟩ := dense_anchor U hU V hV
  exact ⟨W,hW,genuine_of_anchor W hd z hw⟩

end
end SingleCopyGisin.Svetlichny
