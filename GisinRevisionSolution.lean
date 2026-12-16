module

public import PrivateTimeOrderedMain
public import PrivateHaarAssembly

@[expose] public section
namespace SingleCopyGisin.Svetlichny

theorem single_copy_svetlichny_counterexample :
    ∃ d : ℕ, 2 ≤ d ∧ ∃ V : Encoder (triple d), Genuine (encoded V) ∧ POVMLocal V := by
  obtain ⟨d, hd, V, hG, hPOVM, _⟩ := PrivateHaar.literal_haar_counterexample
  exact ⟨d, hd, V, hG, hPOVM⟩

end SingleCopyGisin.Svetlichny

#print axioms SingleCopyGisin.TimeOrdered.orderInvariant_gisin
#print axioms SingleCopyGisin.Svetlichny.single_copy_svetlichny_counterexample
