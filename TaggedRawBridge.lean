module

public import RankPairDPencil
public import OutsidePairBridge
public import TaggedFrameScaling

@[expose] public section

namespace SingleCopyGisin
open scoped BigOperators

abbrev front0 {r n : ℕ} (e : Fin (3+r) ≃ Fin n) := e (Fin.castAdd r (0 : Fin 3))
abbrev front1 {r n : ℕ} (e : Fin (3+r) ≃ Fin n) := e (Fin.castAdd r (1 : Fin 3))
abbrev front2 {r n : ℕ} (e : Fin (3+r) ≃ Fin n) := e (Fin.castAdd r (2 : Fin 3))

theorem front_ne {r n : ℕ} (e : Fin (3+r) ≃ Fin n)
    {a b : Fin 3} (h : a ≠ b) : e (Fin.castAdd r a) ≠ e (Fin.castAdd r b) :=
  fun hh => h (Fin.castAdd_injective 3 r (e.injective hh))

theorem tail_ne_front {r n : ℕ} (e : Fin (3+r) ≃ Fin n) (j : Fin r) (s : Fin 3) :
    e (Fin.natAdd 3 j) ≠ e (Fin.castAdd r s) := by
  intro h
  have hh := congrArg Fin.val (e.injective h)
  simp at hh
  omega

def sourceSite {r n : ℕ} (e : Fin (3+r) ≃ Fin n) :
    OutsideQubits (front0 e) (front1 e) :=
  ⟨front2 e,front_ne e (by decide),front_ne e (by decide)⟩

def tailSite {r n : ℕ} (e : Fin (3+r) ≃ Fin n) (j : Fin r) :
    OutsideQubits (front0 e) (front1 e) :=
  ⟨e (Fin.natAdd 3 j),tail_ne_front e j 0,tail_ne_front e j 1⟩

noncomputable def tripleSpectatorEquiv {r n : ℕ} (e : Fin (3+r) ≃ Fin n) :
    Unit ⊕ Fin r ≃ OutsideQubits (front0 e) (front1 e) :=
  Equiv.ofBijective (Sum.elim (fun _ => sourceSite e) (tailSite e)) (by
    refine ⟨?_,?_⟩
    · intro i j h
      cases i with
      | inl u =>
        cases u
        cases j with
        | inl v => cases v; rfl
        | inr v => exact (tail_ne_front e v 2 (congrArg Subtype.val h).symm).elim
      | inr u =>
        cases j with
        | inl v => exact (tail_ne_front e u 2 (congrArg Subtype.val h)).elim
        | inr v =>
          have hv := congrArg Fin.val (e.injective (congrArg Subtype.val h))
          change 3 + u.val = 3 + v.val at hv
          exact congrArg Sum.inr (Fin.ext (by omega) : u = v)
    · intro j
      obtain ⟨i,hi⟩ := e.surjective j.val
      induction i using Fin.addCases with
      | left s =>
        fin_cases s
        · exact (j.property.1 hi.symm).elim
        · exact (j.property.2 hi.symm).elim
        · exact ⟨Sum.inl (),Subtype.ext hi⟩
      | right s => exact ⟨Sum.inr s,Subtype.ext hi⟩)

@[simp] theorem tripleSpectatorEquiv_source {r n : ℕ} (e : Fin (3+r) ≃ Fin n) :
    tripleSpectatorEquiv e (Sum.inl ()) = sourceSite e := rfl

@[simp] theorem tripleSpectatorEquiv_tail {r n : ℕ} (e : Fin (3+r) ≃ Fin n) (j : Fin r) :
    tripleSpectatorEquiv e (Sum.inr j) = tailSite e j := rfl

noncomputable def tripleSpecWordEquiv {r n : ℕ} (e : Fin (3+r) ≃ Fin n) :
    (Fin 2 × (Fin r → Fin 2)) ≃ (OutsideQubits (front0 e) (front1 e) → Fin 2) where
  toFun kw j := (Sum.elim (fun _ => kw.1) kw.2) ((tripleSpectatorEquiv e).symm j)
  invFun z := (z (sourceSite e),fun j => z (tailSite e j))
  left_inv kw := by
    have H := (tripleSpectatorEquiv e).symm_apply_apply (Sum.inl ())
    have H' (j : Fin r) := (tripleSpectatorEquiv e).symm_apply_apply (Sum.inr j)
    simp only [tripleSpectatorEquiv_source] at H
    simp only [tripleSpectatorEquiv_tail] at H'
    apply Prod.ext
    · simp [H]
    · funext j; simp [H' j]
  right_inv z := by
    funext j
    obtain ⟨j,rfl⟩ := (tripleSpectatorEquiv e).surjective j
    simp only [Equiv.symm_apply_apply]
    cases j with
    | inl u => cases u; rfl
    | inr j => rfl

@[simp] theorem tripleSpecWordEquiv_source_apply {r n : ℕ}
    (e : Fin (3+r) ≃ Fin n) (k : Fin 2) (w : Fin r → Fin 2) :
    tripleSpecWordEquiv e (k,w) (sourceSite e) = k := by
  change (Sum.elim (fun _ => k) w) ((tripleSpectatorEquiv e).symm (sourceSite e)) = _
  rw [← tripleSpectatorEquiv_source e,Equiv.symm_apply_apply]
  rfl

@[simp] theorem tripleSpecWordEquiv_tail_apply {r n : ℕ}
    (e : Fin (3+r) ≃ Fin n) (k : Fin 2) (w : Fin r → Fin 2) (j : Fin r) :
    tripleSpecWordEquiv e (k,w) (tailSite e j) = w j := by
  change (Sum.elim (fun _ => k) w) ((tripleSpectatorEquiv e).symm (tailSite e j)) = _
  rw [← tripleSpectatorEquiv_tail e j,Equiv.symm_apply_apply]
  rfl

theorem triple_wordSplit_symm {r n : ℕ} (e : Fin (3+r) ≃ Fin n)
    (F : QubitFrame n) (h0 : F.first = front0 e) (h1 : F.second = front1 e)
    (k a b : Fin 2) (w : Fin r → Fin 2) :
    F.wordSplit.symm ((a,b),fun j => tripleSpecWordEquiv e (k,w) ⟨j.val,
      h0 ▸ j.property.1,h1 ▸ j.property.2⟩) =
      tripleFiber e (threeWord k a b) w := by
  funext t
  have hF : ∀ j : F.Spectators, F.wordSplit.symm ((a,b),fun j =>
      tripleSpecWordEquiv e (k,w) ⟨j.val,h0 ▸ j.property.1,h1 ▸ j.property.2⟩)
      j.val = tripleSpecWordEquiv e (k,w) ⟨j.val,h0 ▸ j.property.1,h1 ▸ j.property.2⟩ :=
    fun j => F.wordSplit_symm_spectator a b _ j
  obtain ⟨q,rfl⟩ := e.surjective t
  induction q using Fin.addCases with
  | left u =>
    rw [tripleFiber_front]
    fin_cases u
    · have h : e (Fin.castAdd r (0 : Fin 3)) = F.first := h0.symm
      change F.wordSplit.symm ((a,b),_) (front0 e) = a
      exact (congrArg (F.wordSplit.symm ((a,b),fun j => tripleSpecWordEquiv e (k,w) ⟨j.val,h0 ▸ j.property.1,h1 ▸ j.property.2⟩)) h).trans (F.wordSplit_symm_first a b _)
    · have h : e (Fin.castAdd r (1 : Fin 3)) = F.second := h1.symm
      change F.wordSplit.symm ((a,b),_) (front1 e) = b
      exact (congrArg (F.wordSplit.symm ((a,b),fun j => tripleSpecWordEquiv e (k,w) ⟨j.val,h0 ▸ j.property.1,h1 ▸ j.property.2⟩)) h).trans (F.wordSplit_symm_second a b _)
    · let j : F.Spectators := ⟨front2 e,by simp [h0,h1]⟩
      exact (hF j).trans (tripleSpecWordEquiv_source_apply e k w)
  | right u =>
    rw [tripleFiber_tail]
    let j : F.Spectators := ⟨(tailSite e u).val,by simpa [h0,h1] using (tailSite e u).property⟩
    exact (hF j).trans (tripleSpecWordEquiv_tail_apply e k w u)

theorem taggedTriplePencil_scale {r n : ℕ} (e : Fin (3+r) ≃ Fin n)
    (ψ : QubitState n) (x : OutsideSettings (front0 e) (front1 e))
    (η : Fin r → Fin 2 → ℂ) (c : Fin r → ℂ)
    (hc : ∀ j t, star ((x (tailSite e j)).coef t 1) = c j * η j t) :
    (taggedFrame (front0 e) (front1 e) (front_ne e (by decide)) x).triplePencil ψ
      (sourceSite e) =
      fun k a b => (∏ j, c j) * actualThreePencil e ψ η k a b := by
  classical
  let F := taggedFrame (front0 e) (front1 e) (front_ne e (by decide)) x
  funext k a b
  let G := F.replaceSpectator (sourceSite e) (computationalBasis 2) k
  change G.pairAmplitude ψ (computationalBasis 2) (computationalBasis 2) a b = _
  rw [G.pairAmplitude_computational_as_contraction]
  have hG : G.Spectators = OutsideQubits (front0 e) (front1 e) := rfl
  let H : (Fin 2 × (Fin r → Fin 2)) ≃ (G.Spectators → Fin 2) := tripleSpecWordEquiv e
  rw [← H.sum_comp,Fintype.sum_prod_type]
  have Hword (t : Fin 2) (w : Fin r → Fin 2) :
      G.wordSplit.symm ((a,b),H (t,w)) = tripleFiber e (threeWord t a b) w :=
    triple_wordSplit_symm e G rfl rfl t a b w
  have HB (t : Fin 2) (w : Fin r → Fin 2) :
      (∏ i : G.Spectators, G.spectatorBras i (H (t,w) i)) =
        (if t = k then 1 else 0) * (∏ j, c j * η j (w j)) := by
    change (∏ i : OutsideQubits (front0 e) (front1 e),
      G.spectatorBras i (tripleSpecWordEquiv e (t,w) i)) = _
    rw [← (tripleSpectatorEquiv e).prod_comp (fun i => G.spectatorBras i (tripleSpecWordEquiv e (t,w) i))]
    rw [Fintype.prod_sum_type]
    have hs : G.spectatorBras (sourceSite e) t = if t = k then 1 else 0 := by
      simp [PairFrame.spectatorBras,G,PairFrame.replaceSpectator,computationalBasis,
        HighRank.unitCoord,sourceSite]
    have ht (j : Fin r) : G.spectatorBras (tailSite e j) (w j) = c j * η j (w j) := by
      have hn := tail_ne_front e j 2
      change star ((replaceSite F.input (front2 e) (computationalBasis 2) (e (Fin.natAdd 3 j))).coef
        (w j) (replaceSite F.outcome (front2 e) k (e (Fin.natAdd 3 j)))) = _
      rw [replaceSite_ne _ _ _ _ hn,replaceSite_ne _ _ _ _ hn]
      change star ((F.input (tailSite e j).val).coef (w j) 1) = _
      rw [taggedFrame_outside_input]
      exact hc j (w j)
    simp only [tripleSpectatorEquiv_source,tripleSpectatorEquiv_tail,Fintype.prod_unique]
    change G.spectatorBras (sourceSite e) (tripleSpecWordEquiv e (t,w) (sourceSite e)) *
      (∏ j, G.spectatorBras (tailSite e j) (tripleSpecWordEquiv e (t,w) (tailSite e j))) = _
    simp only [tripleSpecWordEquiv_source_apply,tripleSpecWordEquiv_tail_apply, hs,ht]
  simp_rw [Hword,HB]
  rw [Finset.sum_eq_single k]
  · simp only [if_true,one_mul,Finset.prod_mul_distrib,actualThreePencil,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    change ψ.amp (tripleFiber e (threeWord k a b) t) * ((∏ j, c j) * ∏ j, η j (t j)) =
      (∏ j, c j) * ((∏ j, η j (t j)) * ψ.amp (tripleFiber e (threeWord k a b) t))
    ring
  · intro t _ ht
    simp [ht]
  · simp

#print axioms taggedTriplePencil_scale
end SingleCopyGisin
