module
public import PrivateHaarFourParty
public import PrivateHaarEmpiricalMean
public import PrivateHaarEmpiricalRate

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal
namespace SingleCopyGisin.Svetlichny.PrivateHaar

theorem actual_haar_decay {R : Type} [Fintype R] {S : R → Vec → Prop}
    (F : Tests S) {L : ℝ} (hr : F.Regular L) :
    F.HaarMeasureEncodingDecay (haarSphereMean F) := by
  classical
  apply F.privateHaar_decay_of_four
  intro δ hδ
  let c := δ^2 / (8*(qrUniformScoreC L)^2)
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one hr.1
  have hc : 0 < c := by unfold c qrUniformScoreC; positivity
  refine ⟨c,hc,?_⟩
  have hword (a : ℕ) : Fintype.card (Word (triple (a^2))) = (a^2)^3 := by
    simp [Word,triple,Fintype.card_pi,Finset.prod_const]
  have hto : Tendsto (fun a : ℕ => (a^2)^3) atTop atTop :=
    (tendsto_pow_atTop (by decide : 3 ≠ 0)).comp (tendsto_pow_atTop (by decide : 2 ≠ 0))
  filter_upwards [eventually_ge_atTop (2:ℕ),hto.eventually (qrBadBound_eventually_small hδ)]
    with a ha hb
  intro _
  let Z := Word (triple (a^2))
  let A := Matrix.unitaryGroup Z ℂ
  have hN : 2 ≤ Fintype.card Z := by
    change 2 ≤ Fintype.card (Word (triple (a^2)))
    rw [hword]
    exact ha.trans ((Nat.le_self_pow (by decide : 2 ≠ 0) a).trans (Nat.le_self_pow (by decide : 3 ≠ 0) (a^2)))
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le (by simpa using hN : Fintype.card (Fin 2) ≤ Fintype.card Z)
  let V : A → Encoder (triple (a^2)) := fun U =>
    frameEncoder (U • (EuclideanSpace.basisFun Z ℂ ∘ j))
      (haarFrame_orthonormal j U)
  refine ⟨A,unitaryMeasurableSpace (n:=Z),unitaryHaar (n:=Z),unitaryHaar_probability (n:=Z),V,?_⟩
  intro s hs i
  have hQ := qrEmpirical_card_absTail F hr i hs j hδ hN (by simpa [Z,hword] using hb)
  simp only [frameRawScore_haar_mean F hr i s j] at hQ
  have hm : (unitaryHaar (n:=Z)) {U | δ < |empiricalScore (V U) (F.f i) s-haarSphereMean F i|} ≤
    (unitaryHaar (n:=Z)) {U : A | δ ≤
      |frameRawScore F i s (U • (EuclideanSpace.basisFun Z ℂ ∘ j))-haarSphereMean F i|} := by
    apply measure_mono
    intro U hu
    change δ < |empiricalScore (V U) (F.f i) s-haarSphereMean F i| at hu
    change δ ≤ |frameRawScore F i s (U • (EuclideanSpace.basisFun Z ℂ ∘ j))-haarSphereMean F i|
    exact le_of_lt hu
  refine hm.trans (hQ.trans_eq ?_)
  rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (4:ℝ))]
  congr 2
  push_cast [Z,hword]
  unfold c
  ring

theorem literal_haar_counterexample :
    ∃ d : ℕ, 2 ≤ d ∧ ∃ V : Encoder (triple d),
      Genuine (encoded V) ∧ POVMLocal V ∧ FrameLocal V :=
  PrivateFourParty.manuscript_four_party_counterexample_haar
    (fun f hf _ hr => actual_haar_decay (PrivateFourParty.positiveTestSystem f hf) hr)

#print axioms actual_haar_decay
#print axioms literal_haar_counterexample
end SingleCopyGisin.Svetlichny.PrivateHaar
