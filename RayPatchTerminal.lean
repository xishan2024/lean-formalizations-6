module

public import RayPatchAssembly
public import RankTripleLayout
public import RankThreePencil

@[expose] public section

namespace SingleCopyGisin
open scoped BigOperators Matrix
variable {n : ℕ}

def physicalTwoWord (a b : Fin 2) : Fin 2 → Fin 2 :=
  Fin.cons a (Fin.cons b Fin.elim0)

theorem physicalTwoWord_eta (z : Fin 2 → Fin 2) :
    physicalTwoWord (z 0) (z 1) = z := by funext j; fin_cases j <;> rfl

theorem genuine_qubit_pair_det_nonzero (φ : QubitState 2) (hg : Genuine φ) :
    Matrix.det (fun a b => φ.amp (physicalTwoWord a b)) ≠ 0 := by
  intro hz
  let M := fun a b => φ.amp (physicalTwoWord a b)
  have H : qubitMinor M = 0 := by
    change (Matrix.of M).det = 0 at hz
    simpa [qubitMinor,Matrix.det_fin_two] using hz
  obtain ⟨u,v,huv⟩ := factor_of_zero_minors M (allMinorsZero_of_qubitMinor_zero M H)
  apply genuine_qubit_forbids_fixed_site_factor φ hg (by decide) (0 : Fin 2)
    u (fun z => v (z 1))
  intro z
  have H := congrFun (congrFun huv (z 0)) (z 1)
  change φ.amp (physicalTwoWord (z 0) (z 1)) = _ at H
  rw [physicalTwoWord_eta] at H
  simpa [Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)] using! H

private theorem exists_pair_layout (a b : Fin n) (hab : a ≠ b) :
    ∃ e : Fin (2+(n-2)) ≃ Fin n,
      e (Fin.castAdd (n-2) 0) = a ∧ e (Fin.castAdd (n-2) 1) = b ∧
      ∀ j : Fin (n-2), e (Fin.natAdd 2 j) ≠ a ∧ e (Fin.natAdd 2 j) ≠ b := by
  let g : Fin 2 → Fin n := Fin.cons a (Fin.cons b Fin.elim0)
  have hg : Function.Injective g := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact (hab h).elim | exact (hab h.symm).elim
  let f : Fin 2 ↪ Fin n := ⟨g,hg⟩
  obtain ⟨e,hf,ht⟩ := exists_front_embedding_layout f
  exact ⟨e,hf 0,hf 1,fun j => ⟨fun h => ht j ⟨0,h.symm⟩,fun h => ht j ⟨1,h.symm⟩⟩⟩

/-- A genuinely entangled state has a rank-two physical fiber on each
    specified pair in every nonempty open patch of outside bra data. -/
theorem RayPatch.terminal_nonzero_det {ψ : QubitState n} (hψ : Genuine ψ)
    {k : ℕ} {S : Finset (Fin n)} {a b : Fin n} (hab : a ≠ b)
    (W : RayPatch ψ k S a b) :
    ∃ z ∈ W.region, ∃ x : OutsideSettings a b, RealizesOutside x z ∧
      Matrix.det (fun i j => (taggedFrame a b hab x).pairAmplitude ψ
        (computationalBasis 2) (computationalBasis 2) i j) ≠ 0 := by
  classical
  let r := n-2
  obtain ⟨e,he₀,he₁,het⟩ := exists_pair_layout a b hab
  let tail (j : Fin r) : OutsideQubits a b := ⟨e (Fin.natAdd 2 j),het j⟩
  have hInject : Function.Injective tail := by
    intro i j H
    have H' := e.injective (congrArg Subtype.val H)
    apply Fin.ext
    have H'' := congrArg Fin.val H'
    change 2+i.val = 2+j.val at H''
    omega
  have hSurj : Function.Surjective tail := by
    intro j
    obtain ⟨l,hl⟩ := e.surjective j.val
    revert hl
    refine Fin.addCases (m := 2) (n := r) ?_ ?_ l
    · intro i H
      fin_cases i
      · exact (j.property.1 (H.symm.trans he₀)).elim
      · exact (j.property.2 (H.symm.trans he₁)).elim
    · intro i H
      exact ⟨i,Subtype.ext H⟩
  let E := Equiv.ofBijective tail ⟨hInject,hSurj⟩
  let vToZ (v : Fin r → Fin 2 → ℂ) : OutsideBras a b := fun j => v (E.symm j)
  have hCon : Continuous vToZ := continuous_pi fun _ => continuous_apply _
  let U := vToZ ⁻¹' W.region
  have hn : U.Nonempty := by
    obtain ⟨z,hz⟩ := W.nonempty
    refine ⟨fun j => z (E j),?_⟩
    simpa [U,vToZ] using hz
  obtain ⟨v,hv,φ,hφ,c,hc,H⟩ := choose_reordered_tail_bras_in_open_patch
    (m := 2) (r := r) (by decide) e ψ hψ U (W.isOpen.preimage hCon) hn
  let z := vToZ v
  have hz : z ∈ W.region := hv
  obtain ⟨x,hx⟩ := exists_exact_outside_tags z (W.nonzero z hz)
  choose scale hscale hX using hx
  let F := taggedFrame a b hab x
  have Fprod (t : OutsideQubits a b → Fin 2) :
      (∏ j : OutsideQubits a b, F.spectatorBras j (t j)) =
        (∏ j, scale j) * ∏ j, z j (t j) := by
    have Hl (j : OutsideQubits a b) : F.spectatorBras j (t j) = scale j * z j (t j) := by
      change star ((F.input j.val).coef (t j) 1) = _
      rw [taggedFrame_outside_input hab x j,hX]
    simp_rw [Hl,Finset.prod_mul_distrib]
  let Z (w : Fin r → Fin 2) : OutsideQubits a b → Fin 2 := fun j => w (E.symm j)
  have word (i j : Fin 2) (w : Fin r → Fin 2) :
      F.wordSplit.symm ((i,j), Z w) = fun k =>
        Fin.append (physicalTwoWord i j) w (e.symm k) := by
    funext k
    obtain ⟨l,rfl⟩ := e.surjective k
    rw [e.symm_apply_apply]
    refine Fin.addCases (m := 2) (n := r) ?_ ?_ l
    · intro p
      fin_cases p
      · change F.wordSplit.symm ((i,j),Z w) (e (Fin.castAdd (n-2) (0 : Fin 2))) =
            Fin.append (physicalTwoWord i j) w (Fin.castAdd (n-2) (0 : Fin 2))
        rw [he₀,Fin.append_left]
        exact F.wordSplit_symm_first i j (Z w)
      · change F.wordSplit.symm ((i,j),Z w) (e (Fin.castAdd (n-2) (1 : Fin 2))) =
            Fin.append (physicalTwoWord i j) w (Fin.castAdd (n-2) (1 : Fin 2))
        rw [he₁,Fin.append_left]
        exact F.wordSplit_symm_second i j (Z w)
    · intro p
      rw [Fin.append_right]
      change F.wordSplit.symm ((i,j), Z w) (E p).val = _
      exact (F.wordSplit_symm_spectator i j (Z w) (E p)).trans (congrArg w (E.symm_apply_apply p))
  have amp (i j : Fin 2) :
      F.pairAmplitude ψ (computationalBasis 2) (computationalBasis 2) i j =
        ((∏ t, scale t)*c) * φ.amp (physicalTwoWord i j) := by
    rw [F.pairAmplitude_computational_as_contraction]
    let PE : (Fin r → Fin 2) ≃ (OutsideQubits a b → Fin 2) :=
      Equiv.piCongrLeft (fun _ => Fin 2) E
    let f (t : F.Spectators → Fin 2) :=
      ψ.amp (F.wordSplit.symm ((i,j),t)) * ∏ l : F.Spectators, F.spectatorBras l (t l)
    have HS : (∑ t, f t) = ∑ w : Fin r → Fin 2, f (PE w) := (PE.sum_comp f).symm
    change (∑ t, f t) = _
    rw [HS]
    unfold f
    have hPE (w : Fin r → Fin 2) : PE w = Z w := by
      funext k
      simp [PE, Z, Equiv.piCongrLeft_apply]
    simp_rw [hPE]
    change (∑ w : Fin r → Fin 2, ψ.amp (F.wordSplit.symm ((i,j), Z w)) *
      ∏ l : OutsideQubits a b, F.spectatorBras l (Z w l)) = _
    simp_rw [Fprod, word i j]
    have hProd (w : Fin r → Fin 2) :
        (∏ j : OutsideQubits a b, z j (Z w j)) = ∏ j : Fin r, v j (w j) := by
      rw [← E.prod_comp]
      simp [vToZ,Z,z]
    simp_rw [hProd,show ∀ (q r : ℂ), q * ((∏ t, scale t) * r) = (∏ t, scale t) * (r*q)
          by intros; ring,← Finset.mul_sum]
    rw [H]
    ring
  refine ⟨z,hz,x,fun i => ⟨scale i,hscale i,hX i⟩,?_⟩
  have nonzero : ((∏ t, scale t)*c) ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun j _ => hscale j)) hc
  have hφdet := genuine_qubit_pair_det_nonzero φ hφ
  change (Matrix.of (F.pairAmplitude ψ (computationalBasis 2) (computationalBasis 2))).det ≠ 0
  simp only [Matrix.det_fin_two,Matrix.of_apply,amp]
  change ((∏ t, scale t)*c * φ.amp _) * (((∏ t, scale t)*c)*φ.amp _) -
      (((∏ t, scale t)*c)*φ.amp _) * (((∏ t, scale t)*c)*φ.amp _) ≠ 0
  convert mul_ne_zero (pow_ne_zero 2 nonzero) hφdet using 1
  erw [Matrix.det_fin_two]
  ring

end SingleCopyGisin

#print axioms SingleCopyGisin.RayPatch.terminal_nonzero_det
