module

public import ActualChartFromRaw

@[expose] public section

namespace SingleCopyGisin
open PairPencil SingleCopyGisin.QubitOpening
variable {n : ℕ}

/-- Either orientation fixes the supplied complete measurement basis,
not merely its label-one projector. -/
theorem exists_oriented_chart_for_raw_pencil (F : QubitFrame n) (ψ : QubitState n)
    (K : Fin 2 → Fin 2 → Fin 2 → ℂ) (flip : Bool) (u : Fin 2 → ℂ) (c : ℂ) (hc : c ≠ 0)
    (hPair : ∀ a b, F.pairAmplitude ψ (computationalBasis 2) (computationalBasis 2) a b =
      c*pencilContract K u a b)
    (V : Basis 2) (v : Fin 2 → ℂ) (d : ℂ)
    (hV : ∀ j, star (V.coef j 1) = d*v j)
    (h : let L := if flip then swapOutput K else K
         let m := matrixToBloch (reducedContract L u)
         minor2 (pencilContract L u) ≠ 0 ∧ m.2 ≠ 0 ∧
           lowerBloch m.2 = ((2*(braBloch (fun i => star (v i))).1)⁻¹ : ℝ) •
             braBloch (fun i => star (v i))) :
    ∃ chart : PairSchmidtChart F (born ψ), (if flip then chart.left else chart.right) = V := by
  cases flip
  · exact ⟨chartOfRawSecond F ψ K u c hc hPair h.1 V v d hV h.2.1 h.2.2,rfl⟩
  · have H (a b : Fin 2) : F.flipFrame.pairAmplitude ψ (computationalBasis 2)
        (computationalBasis 2) a b = c*pencilContract (swapOutput K) u a b := by
      rw [F.flipFrame_amplitude,hPair]
      rfl
    exact ⟨F.flipSchmidtChart (chartOfRawSecond F.flipFrame ψ (swapOutput K) u c hc H
      h.1 V v d hV h.2.1 h.2.2),rfl⟩

end SingleCopyGisin
#print axioms SingleCopyGisin.exists_oriented_chart_for_raw_pencil
