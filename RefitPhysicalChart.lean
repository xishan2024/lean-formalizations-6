module

public import RefitOldTags
public import PhysicalContinuationSeed

@[expose] public section

namespace SingleCopyGisin
open PairPencil SingleCopyGisin.QubitOpening

theorem refit_physical_chart {r n : ℕ} (e : Fin (3+r) ≃ Fin n) (ψ : QubitState n)
    (flip : Bool) (η : Fin r → Fin 2 → ℂ) (u v : Fin 2 → ℂ) (hu : u ≠ 0)
    (tail : Fin r → Basis 2)
    (ht : ∀ i, ∃ c : ℂ, c ≠ 0 ∧ ∀ t, star ((tail i).coef t 1) = c * η i t)
    (V : Basis 2) (hv : ∃ d : ℂ, d ≠ 0 ∧ ∀ t, star (V.coef t 1) = d*v t)
    (hm : let K := orientedThreePencil e ψ flip η
          let m := matrixToBloch (reducedContract K u)
          let v' := fun i => star (v i)
          minor2 (pencilContract K u) ≠ 0 ∧ m.2 ≠ 0 ∧
            lowerBloch m.2 = ((2*(braBloch v').1)⁻¹ : ℝ) • braBloch v') :
    ∃ x : OutsideSettings (front0 e) (front1 e),
      (∀ j, x (tailSite e j) = tail j) ∧ RealizesOutside x (taggedSpectatorJoin e (η,u)) ∧
      ∃ chart : PairSchmidtChart (taggedFrame (front0 e) (front1 e) (front_ne e (by decide)) x)
          (born ψ), (if flip then chart.left else chart.right) = V := by
  obtain ⟨x,hxt,hx⟩ := refit_old_tags e η u hu tail ht
  have Hs := hx (sourceSite e)
  rw [taggedSpectatorJoin_source] at Hs
  obtain ⟨C,hC,HP⟩ := taggedPair_from_raw e ψ x η u (by intro j; rw [hxt]; exact ht j) Hs
  obtain ⟨d,_,hV⟩ := hv
  exact ⟨x,hxt,hx,exists_oriented_chart_for_raw_pencil _ ψ _ flip u C hC HP V v d hV hm⟩

end SingleCopyGisin
#print axioms SingleCopyGisin.refit_physical_chart
