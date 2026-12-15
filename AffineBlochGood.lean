module

public import BlochChartCover
public import AffinePencilDense

@[expose] public section

namespace SingleCopyGisin.PairPencil
open SingleCopyGisin.QubitOpening

noncomputable def sourceChartOfAffine (z : ℂ) : RealBloch :=
  sourceBlochChart (z.re,-z.im)

theorem affine_good_trace_and_minor_dense (K : Fin 2 → Fin 2 → Fin 2 → ℂ)
    (hK : Function.Injective (reducedB K))
    (hDet : ∃ x, minor2 (pencilContract K x) ≠ 0) :
    Dense {z : ℂ | minor2 (pencilContract K (affineSourceRay z)) ≠ 0 ∧
      (reducedBloch K (sourceChartOfAffine z)).2 ≠ 0} := by
  let S : Set ℂ := {z | (reducedBloch K (sourceChartOfAffine z)).2 = 0}
  have hsub : S.Subsingleton := by
    intro u hu v hv
    have eh := sourceBlochChart_zero_output_unique (reducedBlochEquiv K hK) hu hv
    apply Complex.ext
    · exact congrArg Prod.fst eh
    · exact neg_injective (congrArg Prod.snd eh)
  apply ((affine_minor_nonzero_dense K hDet).diff_finite hsub.finite).mono
  intro z hz
  exact ⟨hz.1,hz.2⟩

#print axioms affine_good_trace_and_minor_dense
end SingleCopyGisin.PairPencil
