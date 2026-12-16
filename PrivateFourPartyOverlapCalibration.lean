module
public import PrivateFourPartyCalibration
public import PrivateFourPartyInverse
public import PrivateFourPartyCoupling

@[expose] public section
namespace SingleCopyGisin.Svetlichny.PrivateFourParty
open Sphere
open scoped Matrix
noncomputable section

theorem finite_floor {I : Type} [Fintype I] [Nonempty I] (f : I → ℝ)
    (hf : ∀ i, 0 < f i) : ∃ ε : ℝ, 0 < ε ∧ ∀ i, ε ≤ f i := by
  classical
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  exact ⟨f i,hf i,fun j => hi j (Finset.mem_univ _)⟩

set_option maxHeartbeats 500000 in
theorem calibrated_overlaps {I : Type} [Fintype I] [Nonempty I]
    (E : I → I → Prop) (f : I → Vec → ℝ) (z : I → I → Fin 4 → Sphere)
    (hf : ∀ i (v : Sphere), f i v.val ∈ Set.Icc (0:ℝ) 1)
    (hAnchor : ∀ i j, E i j →
      (∀ k, 0 < f i (z i j k).val ∧ 0 < f j (z i j k).val) ∧ IsUnit (anchorMatrix (z i j)).det) :
    ∃ ρ : ℝ, 0 < ρ ∧
      ∀ (T : PositiveTargets (capTest f z (fun _ _ => ρ))),
        (∀ l, ∃ L, 0 ≤ L ∧ CapLip (capTest f z (fun _ _ => ρ) l) L) →
      ∃ K η : ℝ, 0 ≤ K ∧ 0 < η ∧
        ∀ (B : Type) [Fintype B] (N : Ensemble B),
          (∀ l, |signedAverage N (capTest f z (fun _ _ => ρ) l)-T.μ l| < η) →
          ∀ i j, E i j →
          let A := overlapMomentMatrix N.t (measuredReserve N (reservedBump f z (fun _ _ => ρ)) i j)
          IsUnit A.det ∧ ∀ k, ∑ l, |(A⁻¹) k l| ≤ K := by
  classical
  let Good := fun (i j : I) (ε K : ℝ) => 0 < ε ∧ 0 ≤ K ∧ (E i j →
      ∀ (bmin : ℝ), 0 < bmin →
      ∀ (B : Type) [Fintype B] (v : B → Vec) (bump : Fin 4 → B → ℝ),
      (∀ k b, 0 ≤ bump k b) →
      (∀ k, bmin ≤ ∑ b, bump k b) →
      (∀ k b, bump k b ≠ 0 → ∀ l, |v b l - (z i j k).val l| ≤ ε/2) →
      IsUnit (overlapMomentMatrix v bump).det ∧
        ∀ k, ∑ l, |((overlapMomentMatrix v bump)⁻¹) k l| ≤ K/bmin)
  have hGood (i j : I) : ∃ ε K : ℝ, Good i j ε K := by
    by_cases he : E i j
    · obtain ⟨ε,K,hε,hK,hI⟩ := overlap_inverse_uniform (z i j) (hAnchor i j he).2
      exact ⟨ε,K,hε,hK,fun _ => hI⟩
    · exact ⟨1,0,by norm_num,le_rfl,fun h => False.elim (he h)⟩
  choose ε K hεK using hGood
  obtain ⟨q,hq,hq₀⟩ := finite_floor (fun p : I × I => ε p.1 p.2) (fun p => (hεK ..).1)
  let ρ := (q/2)^2
  have hρ : 0 < ρ := by positivity
  refine ⟨ρ,hρ,?_⟩
  intro T hLip
  let g := reservedBump f z (fun _ _ => ρ)
  have hμ (i j : I) (k : Fin 4) (he : E i j) : 0 < T.μ (.inr (i,j,k)) := by
    obtain ⟨L,hL,hR⟩ := hLip (.inr (i,j,k))
    apply T.positive_at (.inr (i,j,k)) (z i j k) _ L hL hR
    change 0 < g i j k (z i j k).val
    have hh : overlapHat (z i j k) ρ (z i j k).val = 1 := by
      change max (1 - square (z i j k) (z i j k) / ρ) 0 = 1
      rw [Sphere.refl]; simp
    dsimp [g,reservedBump]
    rw [hh,mul_one]
    exact div_pos (lt_min ((hAnchor i j he).1 k).1 ((hAnchor i j he).1 k).2) (by positivity)
  let mass : I × I × Fin 4 → ℝ := fun p => if E p.1 p.2.1 then T.μ (.inr p) else 1
  obtain ⟨b,hb,hb₀⟩ := finite_floor mass (fun ⟨i,j,k⟩ => by
    by_cases he : E i j <;> simp [mass,he,hμ])
  let Km := ∑ p : I × I, K p.1 p.2
  have hKm : 0 ≤ Km := Finset.sum_nonneg fun p _ => (hεK p.1 p.2).2.1
  refine ⟨Km/(b/2),b/2,by positivity,by positivity,?_⟩
  intro B _ N hclose i j he
  let bump := measuredReserve N g i j
  have hg (k : Fin 4) (x : B) : 0 ≤ bump k x :=
    mul_nonneg (N.nonneg _) (reservedBump_nonneg _ _ _ _ (fun l => (hf l ⟨_,N.unit x⟩).1) ..)
  have hbump (k : Fin 4) : b/2 ≤ ∑ x, bump k x := by
    have hh : b ≤ T.μ (.inr (i,j,k)) := by simpa [mass,he] using hb₀ (i,j,k)
    have hh' := (abs_lt.mp (hclose (.inr (i,j,k)))).1
    change -(b/2) < (∑ x, bump k x) - T.μ (.inr (i,j,k)) at hh'
    linarith
  have hs (k : Fin 4) (x : B) (hx : bump k x ≠ 0) (l : Fin 3) :
      |N.t x l-(z i j k).val l| ≤ ε i j/2 := by
    let v : Sphere := ⟨N.t x,N.unit x⟩
    have hp : overlapHat (z i j k) ρ v.val ≠ 0 := by
      intro hp; apply hx; simp [bump,measuredReserve,g,reservedBump,v,hp]
    have h := overlapHat_support (z i j k) v ρ hρ hp
    have hh : ((z i j k).val l-v.val l)^2 ≤ square (z i j k) v :=
      Finset.single_le_sum (f := fun l => ((z i j k).val l-v.val l)^2)
        (fun l _ => sq_nonneg _) (Finset.mem_univ l)
    rw [abs_sub_comm]
    exact (abs_le_of_sq_le_sq (hh.trans h.le) (by positivity : 0 ≤ q/2)).trans
      (div_le_div_of_nonneg_right (hq₀ (i,j)) (by norm_num))
  obtain ⟨hU,hK⟩ := (hεK i j).2.2 he (b/2) (by positivity) B N.t bump hg hbump hs
  refine ⟨hU,fun k => (hK k).trans ?_⟩
  exact div_le_div_of_nonneg_right (Finset.single_le_sum (f := fun p : I × I => K p.1 p.2)
    (fun p _ => (hεK p.1 p.2).2.1) (Finset.mem_univ (i,j))) (by positivity)

end
end SingleCopyGisin.Svetlichny.PrivateFourParty
