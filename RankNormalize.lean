module

public import RankContraction

@[expose] public section

namespace SingleCopyGisin
open scoped BigOperators
variable {n m : ℕ} {d : Fin n → ℕ}

noncomputable def otherFin (i : Fin n) : Fin (n-1) ≃ Apart i := by
  classical
  apply Fintype.equivOfCardEq
  rw [Fintype.card_fin,show Fintype.card (Apart i) = Fintype.card {j : Fin n // ¬ j = i} from rfl,
    Fintype.card_subtype_compl]
  have h : Fintype.card {j : Fin n // j = i} = 1 := by
    let e : {j : Fin n // j = i} ≃ Unit :=
      ⟨fun _ => (),fun _ => ⟨i,rfl⟩,fun j => Subtype.ext j.property.symm,fun x => by cases x; rfl⟩
    exact (Fintype.card_congr e).trans (by simp)
  simp [h]

abbrev reindexDims {i : Fin n} (e : Fin m ≃ Apart i) (d : Fin n → ℕ) : Fin m → ℕ := fun j => d (e j).val

def restWordEquiv {i : Fin n} (e : Fin m ≃ Apart i) (d : Fin n → ℕ) :
    Word (reindexDims e d) ≃ RWord d i :=
  Equiv.piCongrLeft (fun j => Fin (d j.val)) e

noncomputable def contractionWeight (ψ : PureState d) (i : Fin n) (x : Fin (d i) → ℂ) : ℝ :=
  ∑ z : RWord d i, ‖rankContract ψ i x z‖ ^ 2

theorem contractionWeight_pos (ψ : PureState d) (i : Fin n) (x : Fin (d i) → ℂ)
    (h : rankContract ψ i x ≠ 0) : 0 < contractionWeight ψ i x := by
  classical
  obtain ⟨z,hz⟩ : ∃ z, rankContract ψ i x z ≠ 0 := by
    by_contra! H
    exact h (funext H)
  have hpos : 0 < ‖rankContract ψ i x z‖ ^ 2 := pow_pos (norm_pos_iff.mpr hz) _
  exact hpos.trans_le (Finset.single_le_sum (fun j _ => sq_nonneg ‖rankContract ψ i x j‖)
    (Finset.mem_univ z))

noncomputable def normalizedContraction (ψ : PureState d) (i : Fin n) (e : Fin m ≃ Apart i)
    (x : Fin (d i) → ℂ) (h : 0 < contractionWeight ψ i x) :
    PureState (reindexDims e d) where
  amp z := rankContract ψ i x (restWordEquiv e d z) / (Real.sqrt (contractionWeight ψ i x) : ℂ)
  norm_one := by
    classical
    simp only [norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt h.le, ← Finset.sum_div]
    rw [(restWordEquiv e d).sum_comp (fun z => ‖rankContract ψ i x z‖^2)]
    change contractionWeight ψ i x / contractionWeight ψ i x = _
    exact div_self h.ne' 

theorem rankContract_nonzero_of_genuine (ψ : PureState d) (i : Fin n) (e : Fin m ≃ Apart i)
    (hm : 2 ≤ m) {x : Fin (d i) → ℂ} (h : rankContractGenuine ψ i x) :
    rankContract ψ i x ≠ 0 := by
  intro hz
  let a : Fin m := ⟨0, by omega⟩
  let b : Fin m := ⟨1, by omega⟩
  let S : Cut (Apart i) := ⟨{e a}, Finset.singleton_nonempty _, by
    intro hu
    have H : e b ∈ ({e a} : Finset (Apart i)) := hu ▸ Finset.mem_univ (e b)
    have hab := e.injective (Finset.mem_singleton.mp H)
    have hval := congrArg Fin.val hab
    simp [a,b] at hval⟩
  exact h S ⟨0,0,fun z => by simp [hz]⟩

theorem normalizedContraction_genuine (ψ : PureState d) (i : Fin n) (e : Fin m ≃ Apart i)
    (x : Fin (d i) → ℂ) (h : 0 < contractionWeight ψ i x)
    (hg : rankContractGenuine ψ i x) : Genuine (normalizedContraction ψ i e x h) := by
  classical
  intro S hS hSu hProduct
  obtain ⟨f,g,hfg⟩ := hProduct
  let T := S.map e.toEmbedding
  have hTm (j : Fin m) : e j ∈ T ↔ j ∈ S := Finset.mem_map' e.toEmbedding
  have hTp : Proper T := by
    refine ⟨hS.map,fun h => hSu (Finset.eq_univ_of_forall fun j => (hTm j).mp (h ▸ Finset.mem_univ _))⟩
  let f' (a : (j : T) → Fin (d j.val.val)) : ℂ :=
    (Real.sqrt (contractionWeight ψ i x) : ℂ) *
      f (fun j => a ⟨e j.val,(hTm j.val).mpr j.property⟩)
  let g' (b : (j : (Tᶜ : Finset (Apart i))) → Fin (d j.val.val)) : ℂ :=
    g (fun j => b ⟨e j.val, Finset.mem_compl.mpr fun hm => Finset.mem_compl.mp j.property ((hTm j.val).mp hm)⟩)
  apply hg ⟨T,hTp⟩
  refine ⟨f',g',fun z => ?_⟩
  have H := hfg ((restWordEquiv e d).symm z)
  change rankContract ψ i x (restWordEquiv e d ((restWordEquiv e d).symm z)) /
    (Real.sqrt (contractionWeight ψ i x) : ℂ) = _ at H
  rw [Equiv.apply_symm_apply] at H
  have hn : (Real.sqrt (contractionWeight ψ i x) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 h).ne'
  rw [div_eq_iff hn] at H
  change rankContract ψ i x z = f' (restrict T z) * g' (restrict Tᶜ z)
  rw [H]
  unfold f' g' restrict
  simp only [restWordEquiv,Equiv.piCongrLeft_symm_apply]
  ring

end SingleCopyGisin
#print axioms SingleCopyGisin.normalizedContraction_genuine
