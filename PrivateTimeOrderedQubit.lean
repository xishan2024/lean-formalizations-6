module
public import PrivateTimeOrderedAggregate
public import PrivateTimeOrderedSpectator
public import StageAssembly

@[expose] public section
namespace SingleCopyGisin.TimeOrdered
open scoped BigOperators
variable {I : Type} [Fintype I] [DecidableEq I]
variable {X A : I → Type} [∀ i, Fintype (A i)]

theorem OrderInvariantK2.contribution_nonneg {p : Config X → Config A → ℝ}
    (M : OrderInvariantK2 p) (c : Cut I) (x : Config X) (a : Config A) :
    0 ≤ M.contribution c x a := by
  obtain ⟨o,-⟩ := Order.exists_prefix (∅ : Finset c.val)
  obtain ⟨t,-⟩ := Order.exists_prefix (∅ : Finset (c.valᶜ : Finset I))
  rw [(M.ordered c o t).represents]
  exact Finset.sum_nonneg fun j _ => mul_nonneg ((M.ordered c o t).weight_nonneg j)
    (mul_nonneg (((M.ordered c o t).component j).left.nonneg _ _)
      (((M.ordered c o t).component j).right.nonneg _ _))

theorem OrderInvariantK2.contribution_le {p : Config X → Config A → ℝ}
    (M : OrderInvariantK2 p) (c : Cut I) (x : Config X) (a : Config A) :
    M.contribution c x a ≤ p x a := by
  rw [M.represents]
  exact Finset.single_le_sum (fun j _ => M.contribution_nonneg j x a) (Finset.mem_univ c)

theorem cut_open_mass_replace_setting {p : Config X → Config A → ℝ} (M : OrderInvariantK2 p)
    (c : Cut I) (x : Config X) (y : Config A) (i : I) (u v : X i) :
    (⟨i,replaceSite x i u,y⟩ : OpenEvent X A).mass (M.contribution c) =
    (⟨i,replaceSite x i v,y⟩ : OpenEvent X A).mass (M.contribution c) := by
  classical
  let S := ({i}ᶜ : Finset I)
  have he : restrict S (replaceSite x i u) = restrict S (replaceSite x i v) := by
    funext j
    have hj : (j : I) ≠ i := fun e => Finset.mem_compl.mp j.property (Finset.mem_singleton.mpr e)
    change replaceSite x i u j.val = replaceSite x i v j.val
    rw [replaceSite_ne _ _ _ _ hj,replaceSite_ne _ _ _ _ hj]
  exact M.contribution_noSignalling c S _ _ (restrict S y) he

section Binary
open _root_.SingleCopyGisin.PairFrame _root_.SingleCopyGisin.PairFrame.Path
local notation "BA" => (fun _ : I => Fin 2)

variable (F : PairFrame X)

theorem _root_.SingleCopyGisin.PairFrame.event_cut_independent_ordered {p : BinTable X} (M : OrderInvariantK2 p) (c : Cut I)
    (u w : X F.first) (v : X F.second) (b : Fin 2) :
    (F.event u v b).mass (M.contribution c) = (F.event w v b).mass (M.contribution c) := by
  unfold event
  rw [F.inputAt_first u v,F.inputAt_first w v]
  exact cut_open_mass_replace_setting M c _ _ _ _ _

/-- One directed conditional step, retaining the original Born mismatch as
    the only error in the new setting. The source mismatch is exactly zero. -/
theorem _root_.SingleCopyGisin.PairFrame.transfer_step_ordered {p : BinTable X} (M : OrderInvariantK2 p) (c : Cut I)
    (u : X F.first) (v w : X F.second) (a b k : Fin 2)
    (hzero : p (F.inputAt u v) (F.outcomeAt (1-a) b) = 0) :
    (F.event u v b).mass (M.contribution c) ≤ (F.event u w k).mass (M.contribution c) +
      p (F.inputAt u w) (F.outcomeAt a (1-k)) := by
  have H := cut_open_mass_replace_setting M c (replaceSite F.input F.first u)
    (F.outcomeAt a b) F.second v w
  change (⟨F.second,F.inputAt u v,F.outcomeAt a b⟩ : OpenEvent X BA).mass (M.contribution c) =
    (⟨F.second,F.inputAt u w,F.outcomeAt a b⟩ : OpenEvent X BA).mass (M.contribution c) at H
  rw [F.row_mass _ u v a b, F.row_mass _ u w a b] at H
  have H' := cut_open_mass_replace_setting M c (replaceSite F.input F.first u)
    (F.outcomeAt a k) F.second v w
  change (⟨F.second,F.inputAt u v,F.outcomeAt a k⟩ : OpenEvent X BA).mass (M.contribution c) =
    (⟨F.second,F.inputAt u w,F.outcomeAt a k⟩ : OpenEvent X BA).mass (M.contribution c) at H'
  rw [F.row_mass _ u v a k, F.row_mass _ u w a k] at H'
  have HR : M.contribution c (F.inputAt u v) (F.outcomeAt a b) ≤
      M.contribution c (F.inputAt u w) (F.outcomeAt a k) +
      M.contribution c (F.inputAt u w) (F.outcomeAt a (1-k)) := by
    have hB : k = b ∨ k = 1-b := by fin_cases k <;> fin_cases b <;> decide
    rcases hB with rfl | rfl
    · linarith [M.contribution_nonneg c (F.inputAt u v) (F.outcomeAt a (1-k))]
    · have hh : 1-(1-b) = b := by fin_cases b <;> decide
      rw [hh] at H' ⊢
      linarith [M.contribution_nonneg c (F.inputAt u v) (F.outcomeAt a (1-b))]
  rw [F.event_mass _ _ _ a b,F.event_mass _ _ _ a k]
  have hz : M.contribution c (F.inputAt u v) (F.outcomeAt (1-a) b) = 0 :=
    le_antisymm ((M.contribution_le c _ _).trans_eq hzero) (M.contribution_nonneg c _ _)
  linarith [M.contribution_le c (F.inputAt u w) (F.outcomeAt a (1-k)),
    M.contribution_nonneg c (F.inputAt u w) (F.outcomeAt (1-a) k)]


variable {F}

theorem _root_.SingleCopyGisin.PairFrame.Path.transfer_ordered (V : Path F) {p : BinTable X} (M : OrderInvariantK2 p) (c : Cut I)
    (hzero : ∀ j < V.length, V.firstMismatch p j = 0) :
    (V.Event 0).mass (M.contribution c) ≤ (V.Event V.length).mass (M.contribution c) +
    ∑ j ∈ Finset.range V.length, V.nextMismatch p j := by
  have aux (N : ℕ) (hN : N ≤ V.length) :
      (V.Event 0).mass (M.contribution c) ≤ (V.Event N).mass (M.contribution c) +
      ∑ j ∈ Finset.range N, V.nextMismatch p j := by
    induction N with
    | zero => simp
    | succ k ih =>
      have hlt : k < V.length := by omega
      have Ht : (V.Event k).mass (M.contribution c) ≤
          (V.Event (k+1)).mass (M.contribution c) + V.nextMismatch p k := by
        unfold Event nextMismatch
        calc
          _ ≤ (F.event (V.aSetting k) (V.bSetting (k+1)) (V.bOutcome (k+1))).mass
              (M.contribution c) + p (F.inputAt (V.aSetting k) (V.bSetting (k+1)))
                (F.outcomeAt (V.aOutcome k) (1 - V.bOutcome (k+1))) :=
              F.transfer_step_ordered M c (V.aSetting k) (V.bSetting k) (V.bSetting (k+1))
                (V.aOutcome k) (V.bOutcome k) (V.bOutcome (k+1)) (hzero k hlt)
          _ = _ := congrArg (fun x : ℝ => x + _) (F.event_cut_independent_ordered M c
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
theorem _root_.SingleCopyGisin.PairFrame.Path.local_chain_of_factor (V : Path F) (Q : BinTable X)
    (m : ℝ) (L : X F.first → Fin 2 → ℝ) (R : X F.second → Fin 2 → ℝ)
    (hm : 0 ≤ m) (hL : ∀ u a, 0 ≤ L u a) (hR : ∀ v b, 0 ≤ R v b)
    (hLs : ∀ u, L u 0 + L u 1 = 1) (hRs : ∀ v, R v 0 + R v 1 = 1)
    (hfactor : ∀ u v a b, Q (F.inputAt u v) (F.outcomeAt a b) = m * (L u a * R v b))
    (hN : 2 ≤ V.length) (hc : V.bSetting V.length = V.bSetting 0)
    (hb : V.bOutcome V.length = 1 - V.bOutcome 0) :
    (V.Event 0).mass Q ≤
      ∑ j ∈ Finset.range V.length, (V.firstMismatch Q j + V.nextMismatch Q j) := by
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
  have hfirst : (V.Event 0).mass Q = m * b 0 := by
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


theorem _root_.SingleCopyGisin.PairFrame.ordered_first_response (F : PairFrame X) (S : Finset I)
    (ha : F.first ∈ S) (hb : F.second ∉ S) (o : Order S)
    (hprefix : ∃ k, o.prefix k = Finset.univ.erase (⟨F.first,ha⟩ : S))
    (Q : OrderedBox o (fun i : S => X i.val) (fun _ => Fin 2)) :
    ∃ (m : ℝ) (L : X F.first → Fin 2 → ℝ),
      0 ≤ m ∧ (∀ u a, 0 ≤ L u a) ∧ (∀ u, L u 0 + L u 1 = 1) ∧
      ∀ u v a b, Q.prob (restrict S (F.inputAt u v)) (restrict S (F.outcomeAt a b)) = m * L u a := by
  let i : S := ⟨F.first,ha⟩
  let x : (j : Apart i) → X j.val.val := fun j => F.input j.val.val
  let y : (j : Apart i) → Fin 2 := fun j => F.outcome j.val.val
  let s₀ := F.input F.first
  let m := ∑ u : Fin 2, orderedSpectatorSlice Q i x y s₀ u
  let L := orderedSpectatorResponse Q i x y s₀ (0 : Fin 2)
  refine ⟨m,L,Finset.sum_nonneg (fun v _ => orderedSpectatorSlice_nonneg Q _ _ _ _ _),
    fun u a => orderedSpectatorResponse_nonneg Q _ _ _ _ _ _ _,?_,?_⟩
  · intro u
    simpa only [L,Fin.sum_univ_two] using
      orderedSpectatorResponse_normalized Q i hprefix x y s₀ u (0 : Fin 2)
  · intro u v a b
    unfold inputAt outcomeAt
    rw [restrict_replaceSite_notMem _ hb,restrict_replaceSite_mem _ ha,
      restrict_replaceSite_notMem _ hb,restrict_replaceSite_mem _ ha]
    exact (orderedSpectatorResponse_scale Q i hprefix x y s₀ u (0 : Fin 2) a).symm

theorem _root_.SingleCopyGisin.PairFrame.ordered_second_response (F : PairFrame X) (S : Finset I)
    (ha : F.first ∉ S) (hb : F.second ∈ S) (o : Order S)
    (hprefix : ∃ k, o.prefix k = Finset.univ.erase (⟨F.second,hb⟩ : S))
    (Q : OrderedBox o (fun i : S => X i.val) (fun _ => Fin 2)) :
    ∃ (m : ℝ) (R : X F.second → Fin 2 → ℝ),
      0 ≤ m ∧ (∀ v b, 0 ≤ R v b) ∧ (∀ v, R v 0 + R v 1 = 1) ∧
      ∀ u v a b, Q.prob (restrict S (F.inputAt u v)) (restrict S (F.outcomeAt a b)) = m * R v b := by
  let i : S := ⟨F.second,hb⟩
  let x : (j : Apart i) → X j.val.val := fun j => F.input j.val.val
  let y : (j : Apart i) → Fin 2 := fun j => F.outcome j.val.val
  let s₀ := F.input F.second
  let m := ∑ u : Fin 2, orderedSpectatorSlice Q i x y s₀ u
  let R := orderedSpectatorResponse Q i x y s₀ (0 : Fin 2)
  refine ⟨m,R,Finset.sum_nonneg (fun v _ => orderedSpectatorSlice_nonneg Q _ _ _ _ _),
    fun u a => orderedSpectatorResponse_nonneg Q _ _ _ _ _ _ _,?_,?_⟩
  · intro v
    simpa only [R,Fin.sum_univ_two] using
      orderedSpectatorResponse_normalized Q i hprefix x y s₀ v (0 : Fin 2)
  · intro u v a b
    unfold inputAt outcomeAt
    rw [restrict_replaceSite_mem _ hb,restrict_replaceSite_notMem _ ha,
      restrict_replaceSite_mem _ hb,restrict_replaceSite_notMem _ ha]
    exact (orderedSpectatorResponse_scale Q i hprefix x y s₀ v (0 : Fin 2) b).symm

def _root_.SingleCopyGisin.PairFrame.AdmitLocalFactor (F : PairFrame X) (Q : BinTable X) : Prop :=
  ∃ (m : ℝ) (L : X F.first → Fin 2 → ℝ) (R : X F.second → Fin 2 → ℝ),
    0 ≤ m ∧ (∀ u a, 0 ≤ L u a) ∧ (∀ v b, 0 ≤ R v b) ∧
    (∀ u, L u 0 + L u 1 = 1) ∧ (∀ v, R v 0 + R v 1 = 1) ∧
    ∀ u v a b, Q (F.inputAt u v) (F.outcomeAt a b) = m * (L u a * R v b)

/-- The order pair is chosen at this separated-pair test: every spectator
precedes that group's single active party. The cut table itself is unchanged. -/
theorem _root_.SingleCopyGisin.PairFrame.choose_orders_local_factor (F : PairFrame X) {p : BinTable X}
    (M : OrderInvariantK2 p) (c : Cut I) (hsep : Separates c.val F.first F.second) :
    ∃ (o : LeftOrder c) (t : RightOrder c),
      ∀ j, F.AdmitLocalFactor ((M.ordered c o t).component j).prob := by
  rcases hsep with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · have ha' : F.first ∉ (c.valᶜ : Finset I) := fun h => Finset.mem_compl.mp h ha
    have hb' : F.second ∈ (c.valᶜ : Finset I) := Finset.mem_compl.mpr hb
    obtain ⟨o,k,hk⟩ := Order.exists_prefix (Finset.univ.erase (⟨F.first,ha⟩ : c.val))
    obtain ⟨t,l,hl⟩ := Order.exists_prefix
      (Finset.univ.erase (⟨F.second,hb'⟩ : (c.valᶜ : Finset I)))
    refine ⟨o,t,fun j => ?_⟩
    let q := (M.ordered c o t).component j
    obtain ⟨m,L,hm,hL,hLs,hQ⟩ := F.ordered_first_response c.val ha hb o ⟨k,hk⟩ q.left
    obtain ⟨n,R,hn,hR,hRs,hR'⟩ := F.ordered_second_response c.valᶜ ha' hb' t ⟨l,hl⟩ q.right
    refine ⟨m*n,L,R,mul_nonneg hm hn,hL,hR,hLs,hRs,fun u v a b => ?_⟩
    change q.prob _ _ = _
    unfold OrderedComponent.prob
    rw [hQ,hR']
    ring
  · have ha' : F.first ∈ (c.valᶜ : Finset I) := Finset.mem_compl.mpr ha
    have hb' : F.second ∉ (c.valᶜ : Finset I) := fun h => Finset.mem_compl.mp h hb
    obtain ⟨o,k,hk⟩ := Order.exists_prefix (Finset.univ.erase (⟨F.second,hb⟩ : c.val))
    obtain ⟨t,l,hl⟩ := Order.exists_prefix
      (Finset.univ.erase (⟨F.first,ha'⟩ : (c.valᶜ : Finset I)))
    refine ⟨o,t,fun j => ?_⟩
    let q := (M.ordered c o t).component j
    obtain ⟨m,L,hm,hL,hLs,hQ⟩ := F.ordered_first_response c.valᶜ ha' hb' t ⟨l,hl⟩ q.right
    obtain ⟨n,R,hn,hR,hRs,hR'⟩ := F.ordered_second_response c.val ha hb o ⟨k,hk⟩ q.left
    refine ⟨m*n,L,R,mul_nonneg hm hn,hL,hR,hLs,hRs,fun u v a b => ?_⟩
    change q.prob _ _ = _
    unfold OrderedComponent.prob
    rw [hQ,hR']
    ring

theorem _root_.SingleCopyGisin.PairFrame.Path.separated_ordered (V : Path F) {p : BinTable X}
    (M : OrderInvariantK2 p) (c : Cut I)
    (hsep : Separates c.val F.first F.second) (hN : 2 ≤ V.length)
    (hc : V.bSetting V.length = V.bSetting 0)
    (hb : V.bOutcome V.length = 1 - V.bOutcome 0)
    (hzero : ∀ j < V.length, V.firstMismatch p j = 0) :
    (V.Event 0).mass (M.contribution c) ≤ ∑ j ∈ Finset.range V.length, V.nextMismatch p j := by
  obtain ⟨o,t,hfactor⟩ := F.choose_orders_local_factor M c hsep
  let D := M.ordered c o t
  have hweighted (k : Fin D.count) :
      D.weight k * (V.Event 0).mass (D.component k).prob ≤
      ∑ j ∈ Finset.range V.length,
        (D.weight k * V.firstMismatch (D.component k).prob j +
         D.weight k * V.nextMismatch (D.component k).prob j) := by
    obtain ⟨m,L,R,hm,hL,hR,hLs,hRs,hQ⟩ := hfactor k
    simp only [← mul_add,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (V.local_chain_of_factor (D.component k).prob m L R hm hL hR hLs hRs hQ hN hc hb)
      (D.weight_nonneg k)
  have hmass : (V.Event 0).mass (M.contribution c) =
      ∑ k, D.weight k * (V.Event 0).mass (D.component k).prob := by
    simp only [OpenEvent.mass_eq_sum,D.represents,Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hmass]
  refine (Finset.sum_le_sum fun k _ => hweighted k).trans ?_
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j hj
  rw [Finset.sum_add_distrib]
  have hA : (∑ k, D.weight k * V.firstMismatch (D.component k).prob j) =
      V.firstMismatch (M.contribution c) j :=
    ((D.represents _ _).symm : _ = _)
  have hB : (∑ k, D.weight k * V.nextMismatch (D.component k).prob j) =
      V.nextMismatch (M.contribution c) j :=
    ((D.represents _ _).symm : _ = _)
  rw [hA,hB]
  have H := M.contribution_le c (F.inputAt (V.aSetting j) (V.bSetting j))
    (F.outcomeAt (1 - V.aOutcome j) (V.bOutcome j))
  change V.firstMismatch (M.contribution c) j ≤ V.firstMismatch p j at H
  rw [hzero j (Finset.mem_range.mp hj)] at H
  have Hr : V.nextMismatch (M.contribution c) j ≤ V.nextMismatch p j := M.contribution_le c _ _
  exact (add_le_add H Hr).trans_eq (zero_add _)
theorem _root_.SingleCopyGisin.PairFrame.Path.separated_ordered_general (V : Path F) {p : BinTable X}
    (M : OrderInvariantK2 p) (c : Cut I)
    (hsep : Separates c.val F.first F.second) (hN : 2 ≤ V.length)
    (hc : V.bSetting V.length = V.bSetting 0)
    (hb : V.bOutcome V.length = 1 - V.bOutcome 0) :
    (V.Event 0).mass (M.contribution c) ≤ ∑ j ∈ Finset.range V.length,
      (V.firstMismatch (M.contribution c) j + V.nextMismatch (M.contribution c) j) := by
  obtain ⟨o,t,hfactor⟩ := F.choose_orders_local_factor M c hsep
  let D := M.ordered c o t
  have hweighted (k : Fin D.count) :
      D.weight k * (V.Event 0).mass (D.component k).prob ≤
      ∑ j ∈ Finset.range V.length,
        (D.weight k * V.firstMismatch (D.component k).prob j +
         D.weight k * V.nextMismatch (D.component k).prob j) := by
    obtain ⟨m,L,R,hm,hL,hR,hLs,hRs,hQ⟩ := hfactor k
    simp only [← mul_add,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (V.local_chain_of_factor (D.component k).prob m L R hm hL hR hLs hRs hQ hN hc hb)
      (D.weight_nonneg k)
  have hmass : (V.Event 0).mass (M.contribution c) =
      ∑ k, D.weight k * (V.Event 0).mass (D.component k).prob := by
    simp only [OpenEvent.mass_eq_sum,D.represents,Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hmass]
  refine (Finset.sum_le_sum fun k _ => hweighted k).trans ?_
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j hj
  rw [Finset.sum_add_distrib]
  have hA : (∑ k, D.weight k * V.firstMismatch (D.component k).prob j) =
      V.firstMismatch (M.contribution c) j :=
    ((D.represents _ _).symm : _ = _)
  have hB : (∑ k, D.weight k * V.nextMismatch (D.component k).prob j) =
      V.nextMismatch (M.contribution c) j :=
    ((D.represents _ _).symm : _ = _)
  rw [hA,hB]

#print axioms PairFrame.Path.separated_ordered
#print axioms PairFrame.Path.transfer_ordered
end Binary
end SingleCopyGisin.TimeOrdered
