module

public import PrivateFourPartyCorrection
public import PrivateFourPartyCapProtocol
public import PrivateFourPartyBumps

@[expose] public section

namespace SingleCopyGisin.Svetlichny.PrivateFourParty
open scoped BigOperators
open Sphere
noncomputable section

variable {I B : Type} [Fintype I] [Fintype B]

/-- The measured directions are split without changing any outcome mass,
and each cap's mass and first moment are the same at every setting. -/
structure MomentCoupling (w : I → ℝ) (m : I → Vec) (N : Ensemble B) (S : I → Vec → Prop)
    extends Coupling w N S where
  mean_eq : ∀ i j, ∑ b, K.prob i b * N.t b j = m i j

theorem massMoment_zero (v : B → Vec) (p : B → ℝ) :
    massMoment v p 0 = ∑ b, p b := by simp [massMoment,liftedBloch]

theorem massMoment_succ (v : B → Vec) (p : B → ℝ) (j : Fin 3) :
    massMoment v p j.succ = ∑ b, p b * v b j := rfl

def measuredCap (N : Ensemble B) (f : I → Vec → ℝ) (i : I) (b : B) : ℝ :=
  N.p b * f i (N.t b)

def measuredReserve (N : Ensemble B) (g : I → I → Fin 4 → Vec → ℝ)
    (i j : I) (k : Fin 4) (b : B) : ℝ :=
  N.p b * g i j k (N.t b)

/-- A fixed cap network and fixed zero-total Bloch target admit corrected
caps for every measurement ensemble close to that target, provided the
four overlap reserves are uniformly well conditioned. -/
theorem measured_cap_moment_coupling (E : I → I → Prop) (root : I)
    (f : I → Vec → ℝ) (g : I → I → Fin 4 → Vec → ℝ) (S : I → Vec → Prop)
    (hs : ∀ i j, E i j → E j i) (hc : ∀ i, Relation.ReflTransGen E root i)
    (hF : ∀ v, dot v v = 1 → ∑ i, f i v = 1)
    (hS : ∀ i v, dot v v = 1 → f i v ≠ 0 → S i v)
    (hSym : ∀ i j, g i j = g j i)
    (hg : ∀ i j k v, dot v v = 1 → 0 ≤ g i j k v)
    (hFit : ∀ i v, dot v v = 1 → ∑ j, ∑ k, g i j k v ≤ f i v)
    (w : I → ℝ) (m : I → Vec) (hw : ∀ i, 0 < w i)
    (hW : ∑ i, w i = 1) (hM : ∀ j, ∑ i, w i * m i j = 0)
    (K : ℝ) (hK : 0 ≤ K) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (B : Type) [Fintype B] (N : Ensemble B),
      (∀ i j, i ≠ j → E i j → IsUnit (overlapMomentMatrix N.t (measuredReserve N g i j)).det) →
      (∀ i j k, i ≠ j → E i j →
        ∑ l, |((overlapMomentMatrix N.t (measuredReserve N g i j))⁻¹) k l| ≤ K) →
      (∀ i k, |Fin.cases (w i) (fun j => w i*m i j) k -
        massMoment N.t (measuredCap N f i) k| < ε) →
      Nonempty (MomentCoupling w m N S) := by
  obtain ⟨ε,hε,hcorrect⟩ := uniform_cap_moment_correction E root hs hc K hK
  refine ⟨ε,hε,?_⟩
  intro B _ N hdet hInv hclose
  let μ : I → Fin 4 → ℝ := fun i k => Fin.cases (w i) (fun j => w i*m i j) k
  have htot (k : Fin 4) : ∑ i, μ i k = ∑ i, massMoment N.t (measuredCap N f i) k := by
    have hc' (b : B) : ∑ i, measuredCap N f i b = N.p b := by
      simp only [measuredCap,← Finset.mul_sum,hF _ (N.unit b),mul_one]
    refine Fin.cases ?_ (fun j => ?_) k
    · simp only [μ,Fin.cases_zero,massMoment_zero,hW]
      rw [Finset.sum_comm]
      simp only [hc',N.total]
    · simp only [μ,Fin.cases_succ,massMoment_succ,hM]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul,hc',N.mean]
  have he (i a : I) : measuredReserve N g i a = measuredReserve N g a i := by
    unfold measuredReserve
    rw [hSym i a]
  have hn (i j : I) (k : Fin 4) (b : B) : 0 ≤ measuredReserve N g i j k b :=
    mul_nonneg (N.nonneg b) (hg _ _ _ _ (N.unit b))
  have hfit (i : I) (b : B) : ∑ j, ∑ k, measuredReserve N g i j k b ≤ measuredCap N f i b := by
    simp only [measuredReserve,← Finset.mul_sum,measuredCap]
    exact mul_le_mul_of_nonneg_left (hFit i _ (N.unit b)) (N.nonneg b)
  obtain ⟨q,hq,hpres,hqμ,hzero⟩ := hcorrect B N.t (measuredCap N f) (measuredReserve N g) μ
    he hn hfit hdet hInv htot hclose
  have hq₀ (i : I) : ∑ b, q i b = w i := by
    rw [← massMoment_zero N.t (q i),hqμ]
    rfl
  let Q : Response I B :=
    ⟨fun i b => q i b/w i,fun i b => div_nonneg (hq i b) (hw i).le,
      fun i => by rw [← Finset.sum_div,hq₀,div_self (hw i).ne']⟩
  refine ⟨⟨⟨Q,?_,?_⟩,?_⟩⟩
  · intro b
    simp only [Q,mul_div_cancel₀ _ (hw _).ne',hpres,measuredCap,← Finset.mul_sum,
      hF _ (N.unit b),mul_one]
  · intro i b h
    apply hS i _ (N.unit b)
    intro hF'
    apply h
    change q i b / w i = 0
    have hp : measuredCap N f i b = 0 := by simp [measuredCap,hF']
    rw [hzero i b hp,zero_div]
  · intro i j
    change (∑ b, (q i b / w i) * N.t b j) = _
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div,← massMoment_succ N.t (q i) j,hqμ]
    dsimp [μ]
    exact mul_div_cancel_left₀ _ (hw i).ne'

end
end SingleCopyGisin.Svetlichny.PrivateFourParty
