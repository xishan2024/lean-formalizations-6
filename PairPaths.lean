module

public import PairFrame

@[expose] public section

namespace SingleCopyGisin
open scoped BigOperators
variable {I : Type} [Fintype I] [DecidableEq I]
variable {X : I → Type}
local notation "A" => (fun _ : I => Fin 2)

namespace PairFrame
variable (F : PairFrame X)

/-- The concrete finite measurement tests of Eq. (6)–(7). Outcome labels
    need not be uniform when a basis occurs more than once in the path. -/
structure Path where
  length : ℕ
  aSetting : ℕ → X F.first
  bSetting : ℕ → X F.second
  aOutcome : ℕ → Fin 2
  bOutcome : ℕ → Fin 2

namespace Path
variable {F}

def firstMismatch (V : Path F) (p : BinTable X) (k : ℕ) : ℝ :=
  p (F.inputAt (V.aSetting k) (V.bSetting k)) (F.outcomeAt (1 - V.aOutcome k) (V.bOutcome k))

def nextMismatch (V : Path F) (p : BinTable X) (k : ℕ) : ℝ :=
  p (F.inputAt (V.aSetting k) (V.bSetting (k+1))) (F.outcomeAt (V.aOutcome k) (1 - V.bOutcome (k+1)))

def Event (V : Path F) (k : ℕ) : OpenEvent X A :=
  F.event (V.aSetting k) (V.bSetting k) (V.bOutcome k)

/-- Eq. (5) for genuine grouped cut mass on the same physical menu. -/
theorem transfer (V : Path F) {p : BinTable X} (M : NS2 p) (c : Cut I)
    (hzero : ∀ j < V.length, V.firstMismatch p j = 0) :
    (V.Event 0).mass (M.cutWeight c) ≤ (V.Event V.length).mass (M.cutWeight c) +
    ∑ j ∈ Finset.range V.length, V.nextMismatch p j := by
  have aux (N : ℕ) (hN : N ≤ V.length) :
      (V.Event 0).mass (M.cutWeight c) ≤ (V.Event N).mass (M.cutWeight c) +
      ∑ j ∈ Finset.range N, V.nextMismatch p j := by
    induction N with
    | zero => simp
    | succ k ih =>
      have hlt : k < V.length := by omega
      have Ht : (V.Event k).mass (M.cutWeight c) ≤
          (V.Event (k+1)).mass (M.cutWeight c) + V.nextMismatch p k := by
        unfold Event nextMismatch
        calc
          _ ≤ (F.event (V.aSetting k) (V.bSetting (k+1)) (V.bOutcome (k+1))).mass
              (M.cutWeight c) + p (F.inputAt (V.aSetting k) (V.bSetting (k+1)))
                (F.outcomeAt (V.aOutcome k) (1 - V.bOutcome (k+1))) :=
              F.transfer_step M c (V.aSetting k) (V.bSetting k) (V.bSetting (k+1))
                (V.aOutcome k) (V.bOutcome k) (V.bOutcome (k+1)) (hzero k hlt)
          _ = _ := congrArg (fun x : ℝ => x + _) (F.event_cut_independent M c
                (V.aSetting k) (V.aSetting (k+1)) (V.bSetting (k+1)) (V.bOutcome (k+1)))
      rw [Finset.sum_range_succ]
      calc
        _ ≤ _ := ih (by omega)
        _ ≤ _ := (add_le_add_left Ht _).trans_eq (by ac_rfl)
  exact aux V.length le_rfl

private theorem complement_add (R : Fin 2 → ℝ) (h : R 0 + R 1 = 1) (i : Fin 2) :
    R (1-i) = 1 - R i := by
  fin_cases i
  · change R 1 = 1 - R 0; linarith
  · change R 0 = 1 - R 1; linarith

/-- Per product component, a closed settings path with different endpoints
    cannot retain the starting marginal at zero total mismatch cost. -/
theorem local_chain (V : Path F) {c : Cut I} (Q : Component X A c)
    (hsep : Separates c.val F.first F.second) (hN : 2 ≤ V.length)
    (hc : V.bSetting V.length = V.bSetting 0)
    (hb : V.bOutcome V.length = 1 - V.bOutcome 0) :
    (V.Event 0).mass Q.prob ≤
      ∑ j ∈ Finset.range V.length, (V.firstMismatch Q.prob j + V.nextMismatch Q.prob j) := by
  obtain ⟨m,L,R,hm,hL,hR,hLs,hRs,hfactor⟩ := F.pair_factor Q hsep
  let a j := L (V.aSetting j) (V.aOutcome j)
  let b j := R (V.bSetting j) (V.bOutcome j)
  have ha0 j : 0 ≤ a j := hL _ _
  have hb0 j : 0 ≤ b j := hR _ _
  have ha1 j : a j ≤ 1 := by
    dsimp [a]
    linarith [complement_add _ (hLs (V.aSetting j)) (V.aOutcome j), hL (V.aSetting j) (1 - V.aOutcome j)]
  have hb1 j : b j ≤ 1 := by
    dsimp [b]
    linarith [complement_add _ (hRs (V.bSetting j)) (V.bOutcome j), hR (V.bSetting j) (1 - V.bOutcome j)]
  have hclose : b V.length = 1 - b 0 := by
    dsimp [b]; rw [hc,hb]; exact complement_add _ (hRs _) _
  let N := V.length-2
  have hK : N+2 = V.length := by dsimp [N]; omega
  have H := ghz_directed_chain b a N hb0 hb1 ha0 ha1 (by rw [hK]; exact hclose)
  rw [hK] at H
  have H := mul_le_mul_of_nonneg_left H hm
  rw [Finset.mul_sum] at H
  have hfirst : (V.Event 0).mass Q.prob = m * b 0 := by
    unfold Event
    rw [F.event_mass _ _ _ 0 _, hfactor,hfactor]
    change m * (L (V.aSetting 0) 0 * b 0) + m * (L (V.aSetting 0) 1 * b 0) = m * b 0
    linear_combination m * b 0 * hLs (V.aSetting 0)
  rw [hfirst]
  refine H.trans (Finset.sum_le_sum fun j _ => ?_)
  unfold firstMismatch nextMismatch
  rw [hfactor,hfactor,complement_add _ (hLs _) _,complement_add _ (hRs _) _]
  dsimp [a,b]
  ring_nf
  rfl

/-- Eq. (4) for an actual grouped cut with its model weights included.
    The mismatch sums are taken in the common Born table, not in separately
    normalized postselected correlations. -/
theorem separated (V : Path F) {p : BinTable X} (M : NS2 p) (c : Cut I)
    (hsep : Separates c.val F.first F.second) (hN : 2 ≤ V.length)
    (hc : V.bSetting V.length = V.bSetting 0)
    (hb : V.bOutcome V.length = 1 - V.bOutcome 0)
    (hzero : ∀ j < V.length, V.firstMismatch p j = 0) :
    (V.Event 0).mass (M.cutWeight c) ≤ ∑ j ∈ Finset.range V.length, V.nextMismatch p j := by
  classical
  have hweighted (k : Fin M.count) :
      (if M.cut k = c then M.weight k * (V.Event 0).mass (M.box k).prob else 0) ≤
      ∑ j ∈ Finset.range V.length,
        ((if M.cut k = c then M.weight k * V.firstMismatch (M.box k).prob j else 0) +
         (if M.cut k = c then M.weight k * V.nextMismatch (M.box k).prob j else 0)) := by
    by_cases H : M.cut k = c
    · simp only [H,if_true,← mul_add,← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (V.local_chain (M.box k) (H.symm ▸ hsep) hN hc hb)
        (M.weight_nonneg k)
    · simp [H]
  have hmass : (V.Event 0).mass (M.cutWeight c) =
      ∑ k, if M.cut k = c then M.weight k * (V.Event 0).mass (M.box k).prob else 0 := by
    simp only [OpenEvent.mass_eq_sum, NS2.cutWeight]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    by_cases H : M.cut k = c <;> simp [H, Finset.mul_sum, mul_add]
  rw [hmass]
  refine (Finset.sum_le_sum fun k _ => hweighted k).trans ?_
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j hj
  rw [Finset.sum_add_distrib]
  change V.firstMismatch (M.cutWeight c) j + V.nextMismatch (M.cutWeight c) j ≤ _
  have H := M.cutWeight_le c (F.inputAt (V.aSetting j) (V.bSetting j))
    (F.outcomeAt (1 - V.aOutcome j) (V.bOutcome j))
  change V.firstMismatch (M.cutWeight c) j ≤ V.firstMismatch p j at H
  rw [hzero j (Finset.mem_range.mp hj)] at H
  have Hr : V.nextMismatch (M.cutWeight c) j ≤ V.nextMismatch p j := M.cutWeight_le c _ _
  exact (add_le_add H Hr).trans_eq (zero_add _)
end Path
end PairFrame
end SingleCopyGisin

#print axioms SingleCopyGisin.PairFrame.Path.transfer
#print axioms SingleCopyGisin.PairFrame.Path.separated
