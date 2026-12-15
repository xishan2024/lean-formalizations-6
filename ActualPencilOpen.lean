module

public import BlochChartGeneric

@[expose] public section

namespace SingleCopyGisin.PairPencil
open scoped BigOperators Matrix
open SingleCopyGisin.QubitOpening Filter

noncomputable def pencilContract (K : Fin 2 → Fin 2 → Fin 2 → ℂ) (u : Fin 2 → ℂ)
    (a b : Fin 2) : ℂ := ∑ i, K i a b * u i

noncomputable def reducedContract (K : Fin 2 → Fin 2 → Fin 2 → ℂ) (u : Fin 2 → ℂ)
    (b b' : Fin 2) : ℂ := ∑ a, pencilContract K u a b * star (pencilContract K u a b')

theorem reducedContract_identity (K : Fin 2 → Fin 2 → Fin 2 → ℂ) (u : Fin 2 → ℂ) :
    reduceMatrix K (fun i j => u i * star (u j)) = reducedContract K u := by
  ext b b'
  simp only [reduceMatrix,reducedContract,pencilContract,Fin.sum_univ_two,star_add,star_mul]
  ring

/-- A nonsingular physical reduced-pencil map fills a neighborhood of output
Bloch vectors using rank-one projecting bras in the given open source patch. -/
theorem actual_projected_bloch_patch (K : Fin 2 → Fin 2 → Fin 2 → ℂ)
    (hK : Function.Injective (reducedB K)) (w : ℝ × ℝ) (N : Set RealBloch)
    (hNo : IsOpen N) (hN : sourceBlochChart w ∈ N) :
    ∃ x ∈ N, traceLightCone x ∧ 0 < x.1 ∧
      ∀ᶠ y in nhds (reducedBloch K x).2,
      ∃ z ∈ N, ∃ u : Fin 2 → ℂ,
        (∀ i j, hermEntry (blochToHerm z) i j = u i * star (u j)) ∧
        (matrixToBloch (reducedContract K u)).2 = y := by
  obtain ⟨x,hx,hl,hp,htr⟩ := find_transverse_source_in_patch K hK w N (hNo.mem_nhds hN)
  refine ⟨x,hx,hl,hp,?_⟩
  have H := exists_nearby_physical_source_for_output (reducedBlochEquiv K hK)
    x hl hp htr N (hNo.mem_nhds hx)
  filter_upwards [H] with y Hy
  obtain ⟨z,hz,hp',hl',hY⟩ := Hy
  obtain ⟨u,hu⟩ := physical_source_of_bloch z hl' hp'
  refine ⟨z,hz,u,hu,?_⟩
  have HH : (hermEntry (blochToHerm z) : Mat2) = fun i j => u i * star (u j) := by
    funext i j
    exact hu i j
  change (matrixToBloch (reduceMatrix K (hermEntry (blochToHerm z)))).2 = y at hY
  rwa [HH,reducedContract_identity] at hY

end SingleCopyGisin.PairPencil
#print axioms SingleCopyGisin.PairPencil.actual_projected_bloch_patch
