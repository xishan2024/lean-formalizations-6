module

public import PrefixAssembly
public import PhysicalTriplePencil

@[expose] public section

namespace SingleCopyGisin
open scoped BigOperators
variable {n : ℕ} {ψ : QubitState n}

abbrev OutsideQubits (a b : Fin n) := {i : Fin n // i ≠ a ∧ i ≠ b}
abbrev OutsideBras (a b : Fin n) := (i : OutsideQubits a b) → Fin 2 → ℂ
abbrev OutsideSettings (a b : Fin n) := OutsideQubits a b → Basis 2

/-- All exact basis tags are allowed, not just a selected representative
    of a ray. This is important when the basis at the next marked pair
    must be shared literally by two finite measurement menus. -/
def RealizesOutside {a b : Fin n} (x : OutsideSettings a b) (z : OutsideBras a b) : Prop :=
  ∀ i, ∃ c : ℂ, c ≠ 0 ∧ ∀ t, star ((x i).coef t 1) = c * z i t

def OutsideTagged {a b : Fin n} (e : QubitOpen n) (x : OutsideSettings a b) : Prop :=
  ∀ i : OutsideQubits a b, e.input i.val = x i ∧ e.outcome i.val = 1

theorem exists_exact_outside_tags {a b : Fin n} (z : OutsideBras a b) (hz : ∀ i, z i ≠ 0) :
    ∃ x : OutsideSettings a b, RealizesOutside x z := by
  classical
  choose x c hc H using fun i => PairFrame.exists_label_one_basis_for_bra (z i) (hz i)
  exact ⟨x,fun i => ⟨c i,hc i,H i⟩⟩

noncomputable def taggedFrame (a b : Fin n) (hab : a ≠ b) (x : OutsideSettings a b) : QubitFrame n :=
  ⟨a,b,hab,fun i => if h : i ≠ a ∧ i ≠ b then x ⟨i,h⟩ else computationalBasis 2,fun _ => 1⟩

@[simp] theorem taggedFrame_outside_input {a b : Fin n} (hab : a ≠ b)
    (x : OutsideSettings a b) (i : OutsideQubits a b) :
    (taggedFrame a b hab x).input i.val = x i := by simp [taggedFrame,i.property]

theorem taggedFrame_old_matches {a b : Fin n} (hab : a ≠ b) (x : OutsideSettings a b)
    (e : QubitOpen n) (ha : e.active = a) (hx : OutsideTagged e x) (L : Basis 2) :
    ((taggedFrame a b hab x).event L (e.input b) (e.outcome b)).Matches e := by
  refine ⟨ha.symm,?_,?_⟩
  · intro j hj
    change j ≠ a at hj
    change replaceSite (replaceSite (taggedFrame a b hab x).input a L) b (e.input b) j = e.input j
    by_cases hjb : j = b
    · subst j; simp
    · rw [replaceSite_ne _ _ _ _ hjb,replaceSite_ne _ _ _ _ hj,
        taggedFrame_outside_input hab x ⟨j,hj,hjb⟩]
      exact (hx ⟨j,hj,hjb⟩).1.symm
  · intro j hj
    change j ≠ a at hj
    change replaceSite (replaceSite (taggedFrame a b hab x).outcome a 0) b (e.outcome b) j =
      e.outcome j
    by_cases hjb : j = b
    · subst j; simp
    · rw [replaceSite_ne _ _ _ _ hjb,replaceSite_ne _ _ _ _ hj]
      exact (hx ⟨j,hj,hjb⟩).2.symm

theorem taggedFrame_replaceSpectator {a b : Fin n} (hab : a ≠ b)
    (x : OutsideSettings a b) (i : OutsideQubits a b) (U : Basis 2) :
    (taggedFrame a b hab x).replaceSpectator i U 1 =
      taggedFrame a b hab (Function.update x i U) := by
  classical
  have hIn :
      replaceSite (taggedFrame a b hab x).input i.val U =
        (taggedFrame a b hab (Function.update x i U)).input := by
    funext j
    by_cases h : j = i.val
    · subst j; simp [taggedFrame,i.property]
    · rw [replaceSite_ne _ _ _ _ h]
      by_cases hj : j ≠ a ∧ j ≠ b
      · have H : (⟨j,hj⟩ : OutsideQubits a b) ≠ i := fun H => h (congrArg Subtype.val H)
        simp [taggedFrame,hj,H,Function.update]
      · simp [taggedFrame,hj]
  have hOut : replaceSite (fun _ : Fin n => (1 : Fin 2)) i.val 1 = fun _ => 1 :=
    replaceSite_ident _ _
  unfold PairFrame.replaceSpectator
  change (⟨a,b,hab,_,_⟩ : QubitFrame n) = _
  change (⟨a,b,hab,replaceSite (taggedFrame a b hab x).input i.val U,
    replaceSite (fun _ : Fin n => (1 : Fin 2)) i.val 1⟩ : QubitFrame n) = _
  rw [hIn,hOut]
  rfl

/-- Keeping the first party open fixes the second party's exact label-1
    Schmidt basis; all other still-observed settings are unchanged. -/
theorem taggedFrame_canonical_tags {a b d : Fin n} (hab : a ≠ b) (hbd : b ≠ d)
    (xOld : OutsideSettings a b) (xNew : OutsideSettings a d)
    (chart : PairSchmidtChart (taggedFrame a b hab xOld) (born ψ))
    (newBasis : chart.right = xNew ⟨b,hab.symm,hbd⟩)
    (other : ∀ i : OutsideQubits a d, ∀ hi : i.val ≠ b, xOld ⟨i.val,i.property.1,hi⟩ = xNew i) :
    OutsideTagged chart.canonicalEvent xNew := by
  classical
  intro i
  have hi := i.property.1
  change replaceSite (replaceSite (taggedFrame a b hab xOld).input a chart.left) b chart.right i.val = _ ∧
    replaceSite (replaceSite (taggedFrame a b hab xOld).outcome a 0) b 1 i.val = _
  by_cases hb : i.val = b
  · have eqi : i = ⟨b,hab.symm,hbd⟩ := Subtype.ext hb
    subst i; simpa using newBasis
  · simp only [replaceSite_ne _ _ _ _ hb,replaceSite_ne _ _ _ _ hi]
    refine ⟨?_,rfl⟩
    rw [taggedFrame_outside_input hab xOld ⟨i.val,hi,hb⟩]
    exact other i hb

/-- Rotating to the second party leaves the first party's selected
    Schmidt outcome observed; its exact basis tag is retained. -/
theorem taggedFrame_rotated_tags {a b d : Fin n} (hab : a ≠ b) (had : a ≠ d)
    (xOld : OutsideSettings a b) (xNew : OutsideSettings b d)
    (chart : PairSchmidtChart (taggedFrame a b hab xOld) (born ψ))
    (newBasis : chart.left = xNew ⟨a,hab,had⟩)
    (other : ∀ i : OutsideQubits b d, ∀ hi : i.val ≠ a, xOld ⟨i.val,hi,i.property.1⟩ = xNew i) :
    OutsideTagged chart.rotatedEvent xNew := by
  classical
  intro i
  have hi := i.property.1
  change replaceSite (replaceSite (taggedFrame a b hab xOld).input a chart.left) b chart.right i.val = _ ∧
    replaceSite (replaceSite (taggedFrame a b hab xOld).outcome a 1) b 1 i.val = _
  by_cases hb : i.val = a
  · have eqi : i = ⟨a,hab,had⟩ := Subtype.ext hb
    subst i; simpa [hab] using newBasis
  · simp only [replaceSite_ne _ _ _ _ hb,replaceSite_ne _ _ _ _ hi]
    refine ⟨?_,rfl⟩
    rw [taggedFrame_outside_input hab xOld ⟨i.val,hb,hi⟩]
    exact other i hb

structure RayPatch (ψ : QubitState n) (k : ℕ) (S : Finset (Fin n)) (a b : Fin n) where
  region : Set (OutsideBras a b)
  isOpen : IsOpen region
  nonempty : region.Nonempty
  nonzero : ∀ z ∈ region, ∀ i, z i ≠ 0
  realize : ∀ z ∈ region, ∀ x : OutsideSettings a b, RealizesOutside x z →
    ∃ P : ChainPrefix ψ k, P.visited k = S ∧ (P.event k).active = a ∧ OutsideTagged (P.event k) x

namespace RayPatch

/-- An open patch yields a real compatible history, as opposed to
    representing only virtual ray data. -/
theorem inhabit {k : ℕ} {S : Finset (Fin n)} {a b : Fin n}
    (W : RayPatch ψ k S a b) :
    ∃ P : ChainPrefix ψ k, P.visited k = S ∧ (P.event k).active = a := by
  obtain ⟨z,hz⟩ := W.nonempty
  obtain ⟨x,hx⟩ := exists_exact_outside_tags z (W.nonzero z hz)
  obtain ⟨P,hS,hA,_⟩ := W.realize z hz x hx
  exact ⟨P,hS,hA⟩

/-- Interface to the analytic pencil. For every requested exact target
    tuple, it supplies an old ray and exact old tuple, together with a true
    conditional Schmidt chart. Geometry is independent of the chosen old
    history returned by the refit. -/
structure Fit {k : ℕ} {S : Finset (Fin n)} {a b c d : Fin n}
    (W : RayPatch ψ k S a b) (hab : a ≠ b) (xNew : OutsideSettings c d) where
  oldRay : OutsideBras a b
  oldInside : oldRay ∈ W.region
  oldBasis : OutsideSettings a b
  oldRealizes : RealizesOutside oldBasis oldRay
  chart : PairSchmidtChart (taggedFrame a b hab oldBasis) (born ψ)
  chooseSide : Bool
  active_new : (if chooseSide then chart.rotatedEvent else chart.canonicalEvent).active = c
  tags_new : OutsideTagged (if chooseSide then chart.rotatedEvent else chart.canonicalEvent) xNew

/-- Refit every old tagged projection in the common history, then append
    the precise physical edge furnishing the requested next tags. -/
theorem refit_append {k : ℕ} {S : Finset (Fin n)} {a b c d : Fin n}
    (W : RayPatch ψ k S a b) (hab : a ≠ b) (hb : b ∉ S) (xNew : OutsideSettings c d)
    (F : Fit W hab xNew) :
    ∃ P : ChainPrefix ψ (k+1), P.visited (k+1) = insert b S ∧
      (P.event (k+1)).active = c ∧ OutsideTagged (P.event (k+1)) xNew := by
  obtain ⟨P,hS,hA,hX⟩ := W.realize F.oldRay F.oldInside F.oldBasis F.oldRealizes
  let ev := if F.chooseSide then F.chart.rotatedEvent else F.chart.canonicalEvent
  have E : PhysicalChainEdge ψ (P.event k) ev b := by
    refine ⟨taggedFrame a b hab F.oldBasis,hA.symm,rfl,F.chart,
      taggedFrame_old_matches hab F.oldBasis (P.event k) hA hX F.chart.left,?_⟩
    by_cases h : F.chooseSide
    · exact Or.inr (by simp only [ev,h,if_true]; exact ⟨rfl,fun _ _ => rfl,fun _ _ => rfl⟩)
    · exact Or.inl (by simp only [ev,h,if_false]; exact ⟨rfl,fun _ _ => rfl,fun _ _ => rfl⟩)
  let P' := P.append b (hS.symm ▸ hb) ev E
  have HK : P'.event (k+1) = ev := P.append_event_last _ _ _ _
  have HV : P'.visited (k+1) = insert b S :=
    (P.append_visited_last _ _ _ _).trans (congrArg (insert b) hS)
  exact ⟨P',HV,HK ▸ F.active_new,HK ▸ F.tags_new⟩

theorem patch_of_fit {k : ℕ} {S : Finset (Fin n)} {a b c d : Fin n}
    (W : RayPatch ψ k S a b) (hab : a ≠ b) (hb : b ∉ S)
    (U : Set (OutsideBras c d)) (hU : IsOpen U) (hUn : U.Nonempty)
    (hpos : ∀ z ∈ U, ∀ i, z i ≠ 0)
    (fit : ∀ z ∈ U, ∀ x : OutsideSettings c d, RealizesOutside x z → Nonempty (Fit W hab x)) :
    Nonempty (RayPatch ψ (k+1) (insert b S) c d) := by
  refine ⟨⟨U,hU,hUn,hpos,?_⟩⟩
  intro z hz x hx
  obtain ⟨F⟩ := fit z hz x hx
  exact W.refit_append hab hb x F

/-- At stage zero all nonzero outside rays and every exact associated tag
    are compatible: the history is just the initial open event. -/
noncomputable def startPatch (ψ : QubitState n) (a b : Fin n) (hab : a ≠ b) :
    RayPatch ψ 0 {a} a b where
  region := {z | ∀ i, z i ≠ 0}
  isOpen := by
    rw [show ({z | ∀ i : OutsideQubits a b, z i ≠ 0} : Set (OutsideBras a b)) =
      ⋂ i : OutsideQubits a b, {z : OutsideBras a b | z i ≠ 0} by ext; simp]
    exact isOpen_iInter_of_finite (fun i => isOpen_ne_fun (continuous_apply i) continuous_const)
  nonempty := ⟨fun _ _ => 1,fun i h => by
    have H := congrFun h (0 : Fin 2)
    exact one_ne_zero H⟩
  nonzero := fun _ H => H
  realize := fun _ _ x _ => by
    let F := taggedFrame a b hab x
    let e : QubitOpen n := ⟨a,F.input,F.outcome⟩
    refine ⟨ChainPrefix.start ψ e,rfl,rfl,?_⟩
    intro i
    exact ⟨taggedFrame_outside_input hab x i,rfl⟩

/-- Close the last marked pair without requiring a further open patch. -/
theorem close_from_chart {k : ℕ} {S : Finset (Fin n)} {a b : Fin n}
    (W : RayPatch ψ k S a b) (hab : a ≠ b) (hb : b ∉ S)
    (z : OutsideBras a b) (hz : z ∈ W.region)
    (x : OutsideSettings a b) (hx : RealizesOutside x z)
    (C : PairSchmidtChart (taggedFrame a b hab x) (born ψ)) :
    ∃ P : ChainPrefix ψ (k+1), P.visited (k+1) = insert b S := by
  obtain ⟨P,hS,hA,hX⟩ := W.realize z hz x hx
  have E : PhysicalChainEdge ψ (P.event k) C.canonicalEvent b :=
    ⟨taggedFrame a b hab x,hA.symm,rfl,C,taggedFrame_old_matches hab x (P.event k) hA hX C.left,
      Or.inl ⟨rfl,fun _ _ => rfl,fun _ _ => rfl⟩⟩
  refine ⟨P.append b (hS.symm ▸ hb) C.canonicalEvent E,?_⟩
  exact (P.append_visited_last _ _ _ _).trans (congrArg (insert b) hS)

theorem close_from_nonzero_det {k : ℕ} {S : Finset (Fin n)} {a b : Fin n}
    (W : RayPatch ψ k S a b) (hab : a ≠ b) (hb : b ∉ S)
    (z : OutsideBras a b) (hz : z ∈ W.region)
    (x : OutsideSettings a b) (hx : RealizesOutside x z)
    (H : Matrix.det (fun i j => (taggedFrame a b hab x).pairAmplitude ψ
      (computationalBasis 2) (computationalBasis 2) i j) ≠ 0) :
    ∃ P : ChainPrefix ψ (k+1), P.visited (k+1) = insert b S := by
  obtain ⟨C⟩ := (taggedFrame a b hab x).nonempty_chart_of_det ψ H
  exact W.close_from_chart hab hb z hz x hx C

/-- The ray-patch induction takes only the true analytic continuation and
    final rank-two fiber as hypotheses. The exact-basis quantifier is not
    weakened to an existential representative at any stage. -/
theorem witness_of_ray_patch_oracle (hn : 2 ≤ n)
    (Allowed : Fin n → Fin n → Prop)
    (initial : ∃ a b : Fin n, a ≠ b ∧ Allowed a b)
    (advance : ∀ {k S a b}, k+2 < n → a ≠ b → b ∉ S → Allowed a b →
      RayPatch ψ k S a b →
      ∃ c d : Fin n, c ≠ d ∧ d ∉ insert b S ∧ Allowed c d ∧
        Nonempty (RayPatch ψ (k+1) (insert b S) c d))
    (close : ∀ {k S a b}, k+2 = n → ∀ hab : a ≠ b, b ∉ S → Allowed a b →
      ∀ W : RayPatch ψ k S a b, ∃ z ∈ W.region, ∃ x : OutsideSettings a b,
        RealizesOutside x z ∧ Matrix.det (fun i j => (taggedFrame a b hab x).pairAmplitude ψ
          (computationalBasis 2) (computationalBasis 2) i j) ≠ 0) :
    HasFiniteNS2Witness ψ := by
  have H (k : ℕ) (hk : k+2 ≤ n) : ∃ S a b, a ≠ b ∧ b ∉ S ∧ Allowed a b ∧
      Nonempty (RayPatch ψ k S a b) := by
    induction k with
    | zero =>
      obtain ⟨a,b,hab,hA⟩ := initial
      exact ⟨{a},a,b,hab,by simpa using hab.symm,hA,⟨startPatch ψ a b hab⟩⟩
    | succ k ih =>
      obtain ⟨S,a,b,hab,hb,hA,⟨W⟩⟩ := ih (by omega)
      obtain ⟨c,d,hcd,hd,hA',W'⟩ := advance (by omega) hab hb hA W
      exact ⟨insert b S,c,d,hcd,hd,hA',W'⟩
  let k := n-2
  have hk : k+2=n := by dsimp [k]; omega
  obtain ⟨S,a,b,hab,hb,hA,⟨W⟩⟩ := H k hk.le
  obtain ⟨z,hz,x,hx,hdet⟩ := close hk hab hb hA W
  obtain ⟨P,_⟩ := W.close_from_nonzero_det hab hb z hz x hx hdet
  exact P.witness_of_full_prefix (by omega) hk

theorem visited_card {k : ℕ} {S : Finset (Fin n)} {a b : Fin n}
    (W : RayPatch ψ k S a b) : S.card = k+1 := by
  obtain ⟨P,hS,_⟩ := W.inhabit
  exact hS ▸ P.count k le_rfl

theorem active_mem_visited {k : ℕ} {S : Finset (Fin n)} {a b : Fin n}
    (W : RayPatch ψ k S a b) : a ∈ S := by
  obtain ⟨P,hS,hA⟩ := W.inhabit
  exact hS ▸ hA ▸ P.active_mem k le_rfl

theorem exists_next_fresh {k : ℕ} {S : Finset (Fin n)} {a b : Fin n}
    (W : RayPatch ψ k S a b) (hk : k+2 < n) (hb : b ∉ S) :
    ∃ d : Fin n, d ∉ insert b S := by
  classical
  by_contra! H
  have HF : insert b S = Finset.univ := Finset.eq_univ_of_forall H
  have HC := congrArg Finset.card HF
  rw [Finset.card_insert_of_notMem hb,W.visited_card,Finset.card_univ,Fintype.card_fin] at HC
  omega

end RayPatch
end SingleCopyGisin

#print axioms SingleCopyGisin.RayPatch.patch_of_fit

#print axioms SingleCopyGisin.RayPatch.witness_of_ray_patch_oracle
