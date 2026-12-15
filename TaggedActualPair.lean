module

public import OrientedChartFromRaw
public import TaggedSpectatorCoordinates

@[expose] public section

namespace SingleCopyGisin
open PairPencil
open scoped BigOperators

theorem taggedPair_from_raw {n r : ℕ} (e : Fin (3+r) ≃ Fin n) (ψ : QubitState n)
    (x : OutsideSettings (front0 e) (front1 e))
    (η : Fin r → Fin 2 → ℂ) (u : Fin 2 → ℂ)
    (ht : ∀ i, ∃ c : ℂ, c ≠ 0 ∧ ∀ t, star ((x (tailSite e i)).coef t 1) = c * η i t)
    (hs : ∃ d : ℂ, d ≠ 0 ∧ ∀ t, star ((x (sourceSite e)).coef t 1) = d*u t) :
    ∃ C : ℂ, C ≠ 0 ∧ ∀ a b,
      (taggedFrame (front0 e) (front1 e) (front_ne e (by decide)) x).pairAmplitude ψ
        (computationalBasis 2) (computationalBasis 2) a b =
      C * pencilContract (actualThreePencil e ψ η) u a b := by
  classical
  choose c hcn hct using ht
  obtain ⟨d,hd,hds⟩ := hs
  let C := ∏ j,c j
  let F := taggedFrame (front0 e) (front1 e) (front_ne e (by decide)) x
  have hF : F.replaceSpectator (sourceSite e) (x (sourceSite e)) 1 = F := by
    change (taggedFrame (front0 e) (front1 e) (front_ne e (by decide)) x).replaceSpectator
      (sourceSite e) (x (sourceSite e)) 1 = _
    rw [taggedFrame_replaceSpectator]
    congr 1
    funext i
    by_cases H : i = sourceSite e <;> simp [Function.update,H]
  refine ⟨C*d,mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun j _ => hcn j)) hd,?_⟩
  intro a b
  change F.pairAmplitude ψ (computationalBasis 2) (computationalBasis 2) a b = _
  calc
    _ = pencilContract (F.triplePencil ψ (sourceSite e))
        (fun t => star ((x (sourceSite e)).coef t 1)) a b := by
      erw [← F.pairAmplitude_eq_pencil,hF]
    _ = _ := by
      rw [show F.triplePencil ψ (sourceSite e) =
        fun k a b => C * actualThreePencil e ψ η k a b from taggedTriplePencil_scale e ψ x η c hct]
      simp only [pencilContract,hds,Fin.sum_univ_two]
      ring

end SingleCopyGisin
#print axioms SingleCopyGisin.taggedPair_from_raw
