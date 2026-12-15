module

public import SchmidtPath
public import FiniteQubitWitness
public import RankProductBorn

@[expose] public section

namespace SingleCopyGisin
open scoped BigOperators
variable {n : ℕ}
abbrev QubitFrame (n : ℕ) := PairFrame (I := Fin n) (fun _ => Basis 2)
abbrev QubitState (n : ℕ) := PureState (fun _ : Fin n => 2)
abbrev QubitOpen (n : ℕ) := OpenEvent (I := Fin n) (fun _ => Basis 2) (fun _ => Fin 2)

namespace PairFrame
variable (F : QubitFrame n)

noncomputable def pairAmplitude (ψ : QubitState n) (U V : Basis 2) (a b : Fin 2) : ℂ :=
  ∑ z : Fin n → Fin 2, (∏ i : Fin n,
    star ((F.inputAt U V i).coef (z i) (F.outcomeAt a b i))) * ψ.amp z

theorem born_eq_pairAmplitude (ψ : QubitState n) (U V : Basis 2) (a b : Fin 2) :
    born ψ (F.inputAt U V) (F.outcomeAt a b) = ‖F.pairAmplitude ψ U V a b‖^2 := rfl

noncomputable def spectatorProd (z : Fin n → Fin 2) : ℂ :=
  ∏ i ∈ (Finset.univ.erase F.first).erase F.second,
    star ((F.input i).coef (z i) (F.outcome i))

theorem prod_coeff_split (U V : Basis 2) (a b : Fin 2) (z : Fin n → Fin 2) :
    (∏ i : Fin n, star ((F.inputAt U V i).coef (z i) (F.outcomeAt a b i))) =
      star (U.coef (z F.first) a) * star (V.coef (z F.second) b) * F.spectatorProd z := by
  let t : Fin n → ℂ := fun i => star ((F.inputAt U V i).coef (z i) (F.outcomeAt a b i))
  have h₁ : F.first ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
  have h₂ : F.second ∈ ((Finset.univ : Finset (Fin n)).erase F.first) :=
    Finset.mem_erase.mpr ⟨F.distinct.symm,Finset.mem_univ _⟩
  have hT₁ : t F.first = star (U.coef (z F.first) a) := by simp [t,inputAt,outcomeAt,F.distinct]
  have hT₂ : t F.second = star (V.coef (z F.second) b) := by simp [t,inputAt,outcomeAt]
  change (∏ i, t i) = _
  rw [← Finset.prod_erase_mul _ t h₁,← Finset.prod_erase_mul _ t h₂,hT₁,hT₂]
  have H : ∏ i ∈ (Finset.univ.erase F.first).erase F.second, t i = F.spectatorProd z := by
    apply Finset.prod_congr rfl
    intro i hi
    have h₂ := (Finset.mem_erase.mp hi).1
    have h₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    simp [t,spectatorProd,inputAt,outcomeAt,h₁,h₂]
  rw [H]
  ring

/-- The original Born amplitude with changed pair bases is obtained by
    merely transforming the 2x2 conditional coefficient matrix. -/
theorem pairAmplitude_change_basis (ψ : QubitState n) (L R U V : Basis 2) (a b : Fin 2) :
    F.pairAmplitude ψ (basisComp L U) (basisComp R V) a b =
      ∑ k : Fin 2, ∑ l : Fin 2,
        star (U.coef k a) * star (V.coef l b) * F.pairAmplitude ψ L R k l := by
  unfold pairAmplitude
  simp_rw [F.prod_coeff_split]
  simp only [basisComp,star_sum,star_mul]
  simp_rw [Finset.mul_sum,Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro z _
  ring

noncomputable def chartOfDiagonal (ψ : QubitState n) (L R : Basis 2) (w : Fin 2 → ℝ)
    (hw : 0 < w 1) (horder : w 1 ≤ w 0)
    (hdiag : ∀ a b, F.pairAmplitude ψ L R a b =
      if a = b then (Real.sqrt (w b) : ℂ) else 0) :
    PairSchmidtChart F (born ψ) where
  weight := w
  nonzero := hw
  ordered := horder
  left := L
  right := R
  identity U V a b := by
    rw [F.born_eq_pairAmplitude, F.pairAmplitude_change_basis]
    congr 1
    simp_rw [hdiag,mul_ite,mul_zero]
    unfold qubitDiagAmplitude
    simp only [Fin.sum_univ_two]
    norm_num
    ring_nf

end PairFrame

structure PhysicalChainEdge (ψ : QubitState n) (old new : QubitOpen n) (added : Fin n) where
  frame : QubitFrame n
  current : frame.first = old.active
  chosen : frame.second = added
  chart : PairSchmidtChart frame (born ψ)
  old_match : (frame.event chart.left (old.input frame.second) (old.outcome frame.second)).Matches old
  new_match : new.Matches chart.canonicalEvent ∨ new.Matches chart.rotatedEvent

theorem qubit_witness_from_schmidt_edges (ψ : QubitState n)
    (events : ℕ → QubitOpen n) (visited : ℕ → Finset (Fin n)) (added : ℕ → Fin n) (N : ℕ)
    (first : visited 0 = {(events 0).active}) (last : visited N = Finset.univ)
    (current : ∀ j < N, (events j).active ∈ visited j)
    (grow : ∀ j < N, visited (j+1) = insert (added j) (visited j))
    (positive : 0 < (events N).mass (born ψ))
    (edges : ∀ j < N, Nonempty (PhysicalChainEdge ψ (events j) (events (j+1)) (added j))) :
    HasFiniteNS2Witness ψ := by
  apply qubit_witness_of_compatible_chain ψ events visited added N first last current grow positive
  intro ε hε j hj
  obtain ⟨S⟩ := edges j hj
  exact S.chart.stage_from_compatible_pair S.current S.chosen S.old_match S.new_match ε hε

theorem OpenEvent.mass_matches_box {I : Type} [Fintype I] [DecidableEq I]
    {X : I → Type} (q : Box X (fun _ => Fin 2))
    (e f : OpenEvent X (fun _ => Fin 2)) (hm : e.Matches f) :
    e.mass q.prob = f.mass q.prob := by
  classical
  obtain ⟨a,x,y⟩ := e
  obtain ⟨b,u,v⟩ := f
  obtain ⟨h,hx,hy⟩ := hm
  change a = b at h
  subst b
  have iu : replaceSite x a (u a) = u := by
    funext j
    by_cases hj : j = a
    · subst j; simp
    · rw [replaceSite_ne _ _ _ _ hj]; exact hx j hj
  have iv (k : Fin 2) : replaceSite y a k = replaceSite v a k := by
    funext j
    by_cases hj : j = a
    · subst j; simp
    · rw [replaceSite_ne _ _ _ _ hj,replaceSite_ne _ _ _ _ hj]; exact hy j hj
  have H :
      (∑ o : Fin 2, q.prob (replaceSite x a (x a)) (replaceSite y a o)) =
      ∑ o : Fin 2, q.prob (replaceSite x a (u a)) (replaceSite y a o) :=
    spectatorSlice_total_independent q a (fun j => x j.val) (fun j => y j.val) (x a) (u a) (y a)
  rw [replaceSite_ident,iu] at H
  simp only [OpenEvent.mass_eq_sum]
  rw [H]
  exact Finset.sum_congr rfl (fun o _ => congrArg (q.prob u) (iv o))

theorem OpenEvent.born_mass_matches (ψ : QubitState n) (e f : QubitOpen n) (hm : e.Matches f) :
    e.mass (born ψ) = f.mass (born ψ) := by
  let Q : Box (fun _ : Fin n => Basis 2) (fun _ => Fin 2) := {
    prob := born ψ
    nonneg := born_nonneg ψ
    total := by
      intro x
      change (∑ a, familyBorn (d := fun _ : Fin n => 2) ψ.amp x a) = 1
      rw [familyParseval]
      exact ψ.norm_one
    noSignalling := by
      change NoSignalling (fun (x : Fin n → Basis 2) a =>
        familyBorn (d := fun _ : Fin n => 2) ψ.amp x a)
      exact familyBorn_nonsignalling (d := fun _ : Fin n => 2) ψ.amp
        (X := fun _ => Basis 2) (fun _ => id) }
  exact OpenEvent.mass_matches_box Q e f hm


theorem PhysicalChainEdge.new_event_positive {ψ : QubitState n} {e f : QubitOpen n}
    {b : Fin n} (S : PhysicalChainEdge ψ e f b) : 0 < f.mass (born ψ) := by
  rcases S.new_match with h | h
  · rw [OpenEvent.born_mass_matches ψ _ _ h, S.chart.canonical_mass]
    exact S.chart.nonzero
  · rw [OpenEvent.born_mass_matches ψ _ _ h, S.chart.rotated_mass]
    exact S.chart.nonzero

theorem qubit_witness_from_nonempty_schmidt_chain (ψ : QubitState n)
    (events : ℕ → QubitOpen n) (visited : ℕ → Finset (Fin n)) (added : ℕ → Fin n) (N : ℕ)
    (hN : 0 < N) (first : visited 0 = {(events 0).active}) (last : visited N = Finset.univ)
    (current : ∀ j < N, (events j).active ∈ visited j)
    (grow : ∀ j < N, visited (j+1) = insert (added j) (visited j))
    (edges : ∀ j < N, Nonempty (PhysicalChainEdge ψ (events j) (events (j+1)) (added j))) :
    HasFiniteNS2Witness ψ := by
  apply qubit_witness_from_schmidt_edges ψ events visited added N first last current grow _ edges
  obtain ⟨S⟩ := edges (N-1) (by omega)
  have H := S.new_event_positive
  rwa [show N-1+1=N by omega] at H

end SingleCopyGisin

#print axioms SingleCopyGisin.qubit_witness_from_nonempty_schmidt_chain
