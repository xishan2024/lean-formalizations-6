module

public import SvetlichnyOrbit

@[expose] public section

namespace SingleCopyGisin.Svetlichny.Rotation
open scoped BigOperators Topology
open Filter
noncomputable section

variable {δ : ℝ} {k : ℕ} {R : Type} [Fintype R] {S : R → Vec → Prop}

theorem area (P : Packing D δ) (hδ : 0 < δ) (hk : 0 < k) (z : Sphere) (g : Sphere → ℝ)
    (hg : ∀ x, 0 ≤ g x) (b : ℝ)
    (hb : ∀ x, Sphere.square x z ≤ 12/(k:ℝ)^2+8*δ → b ≤ g x) :
    let _ : Nonempty P.points := P.nonempty.to_subtype
    b ≤ (Fintype.card (Sphere.Tag k) : ℝ) *
      (Distribution.uniform P.points).mean (fun x => g (point x)) := by
  classical
  let _ : Nonempty P.points := P.nonempty.to_subtype
  let Q := Distribution.uniform P.points
  let t := fun i : P.points => Sphere.tag k (point i.val)
  obtain ⟨y,rfl⟩ := surjective z
  have he (j : Sphere.Tag k) :
      ∑ i ∈ Finset.univ.filter (fun i => t i = j), Q.p i*b ≤ Q.mean (fun i => g (point i)) := by
    by_cases h : ∃ i, t i = j
    · obtain ⟨i,rfl⟩ := h
      obtain ⟨v,hv⟩ := transitive i.val y
      obtain ⟨π,hπ⟩ := P.permute symm refl hδ _ (right v)
      rw [Distribution.mean,← Equiv.sum_comp π,Finset.sum_filter]
      apply Finset.sum_le_sum
      intro a _
      split
      · rename_i ha
        have hd := Sphere.tag_distance hk (show Sphere.tag k (point a.val) =
          Sphere.tag k (point i.val) from ha)
        have hc := Sphere.triangle (point (π a).val) (point (mul a.val v)) (point y)
        rw [Sphere.symm (point (π a).val) (point (mul a.val v)),← hv,isometry] at hc
        have hh := nearby (mul a.val v) (π a).val
        have hl := hπ a
        have hz : Sphere.square (point (π a).val) (point y) ≤ 12/(k:ℝ)^2+8*δ := by
          rw [hv] at hc
          simp only [div_eq_mul_inv] at hd ⊢
          linarith
        exact mul_le_mul_of_nonneg_left (hb _ hz) (Q.nonneg a)
      exact mul_nonneg (Q.nonneg _) (hg _)
    · have hn (i) : t i ≠ j := fun e => h ⟨i,e⟩
      rw [Finset.sum_filter]
      simp only [hn,ite_false,Finset.sum_const_zero]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (Q.nonneg _) (hg _)
  have h := Finset.sum_le_sum (s := Finset.univ) fun j _ => he j
  rw [Finset.sum_fiberwise,← Finset.sum_mul,Q.total,one_mul,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul] at h
  exact h

variable (F : Tests S)

def Lower (w : R → ℝ) := ∀ (k : ℕ), 0 < k → ∀ (z : Sphere) (T : Finset R) (b : ℝ),
  (∀ x : Sphere, Sphere.square x z ≤ 13/(k:ℝ)^2 → b ≤ ∑ i ∈ T, F.f i x.val) →
    b ≤ (Fintype.card (Sphere.Tag k) : ℝ) * ∑ i ∈ T, w i

theorem areas :
    ∃ w : R → ℝ, Limit F w ∧ (∀ i, 0 ≤ w i ∧ w i ≤ 1) ∧ (∑ i, w i = 1) ∧ Lower F w := by
  classical
  let a := fun n : ℕ => (1:ℝ)/(n+1:ℝ)
  have ha (n) : 0 < a n := by unfold a; positivity
  let P := fun n => Classical.choice (exists_packing (ha n))
  let f := fun n => average F (P n)
  have hb (n : ℕ) : f n ∈ Set.Icc (0 : R → ℝ) 1 := by
    let _ : Nonempty (P n).points := (P n).nonempty.to_subtype
    have he (i : R) : 0 ≤ f n i ∧ f n i ≤ 1 :=
      Distribution.mean_range (Distribution.uniform (P n).points)
        (fun x => ⟨F.nonneg i _ (spin_unit _),F.bound i _ (spin_unit _)⟩)
    exact ⟨fun i => (he i).1,fun i => (he i).2⟩
  obtain ⟨w,hw,φ,hφ,ht⟩ := isCompact_Icc.tendsto_subseq hb
  have ht' : Tendsto (fun n => a (φ n)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hsum (n : ℕ) (T : Finset R) :
      let _ : Nonempty (P n).points := (P n).nonempty.to_subtype
      ∑ i ∈ T, f n i = (Distribution.uniform (P n).points).mean
        (fun x => ∑ i ∈ T, F.f i (point x).val) := by
    simp only [f,average,Distribution.mean,Finset.mul_sum,response,point]
    rw [Finset.sum_comm]
  have hc (T : Finset R) : Tendsto (fun n => ∑ i ∈ T, f (φ n) i) atTop (𝓝 (∑ i ∈ T, w i)) :=
    tendsto_finsetSum T fun i _ => tendsto_pi_nhds.mp ht i
  refine ⟨w,?_,fun i => ⟨hw.1 i,hw.2 i⟩,?_,?_⟩
  · intro η hη
    obtain ⟨n,h₁,h₂⟩ := ((ht'.eventually_lt_const hη).and (ht.eventually
      (Metric.ball_mem_nhds _ hη))).exists
    exact ⟨_,ha (φ n),h₁,P (φ n),fun i => by
      simpa only [Real.dist_eq] using! (dist_pi_lt_iff hη).mp (Metric.mem_ball.mp h₂) i⟩
  · apply tendsto_nhds_unique (hc Finset.univ)
    apply tendsto_const_nhds.congr'
    refine Eventually.of_forall fun n => ?_
    dsimp only
    rw [hsum]
    simp only [F.total _ (point _).property,Distribution.mean_const]
  · intro k hk z T b hg
    apply ge_of_tendsto ((hc T).const_mul (Fintype.card (Sphere.Tag k) : ℝ))
    filter_upwards [ht'.eventually_lt_const (show (0:ℝ) < 1/(8*(k:ℝ)^2) by positivity)] with n hn
    rw [hsum]
    refine area _ (ha _) hk z (fun x => ∑ i ∈ T, F.f i x.val)
      (fun x => Finset.sum_nonneg fun i _ => F.nonneg _ _ x.property) b ?_
    intro x hx
    apply hg x
    apply hx.trans
    linarith [show 12/(k:ℝ)^2+8*(1/(8*(k:ℝ)^2)) = 13/(k:ℝ)^2 by field_simp; ring]

end
end SingleCopyGisin.Svetlichny.Rotation
