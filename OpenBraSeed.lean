module

public import TaggedSpectatorCoordinates

@[expose] public section

namespace SingleCopyGisin

theorem exists_first_component_nonzero_in_fiber
    {E : Type*} [TopologicalSpace E] (U : Set (E × (Fin 2 → ℂ)))
    (hU : IsOpen U) (η : E) (hη : η ∈ Prod.fst '' U) :
    ∃ u : Fin 2 → ℂ, (η,u) ∈ U ∧ u 0 ≠ 0 := by
  classical
  obtain ⟨⟨z,v⟩,hv,hz⟩ := hη
  change z = η at hz
  subst z
  let f (t : ℂ) : E × (Fin 2 → ℂ) := (η,fun i => if i = 0 then t else v i)
  have hf : Continuous f := continuous_const.prodMk (continuous_pi (fun i => by
    by_cases hi : i = 0
    · simpa only [hi,if_true] using (continuous_id' : Continuous (fun t : ℂ => t))
    · simpa only [hi,if_false] using
        (continuous_const : Continuous (fun _ : ℂ => v i))))
  have heq : f (v 0) = (η,v) := by
    refine Prod.ext rfl ?_
    funext i
    by_cases hi : i = 0 <;> simp [f,hi]
  have hV : (f ⁻¹' U).Nonempty := ⟨v 0,show f (v 0) ∈ U by rw [heq]; exact hv⟩
  obtain ⟨t,ht,htU⟩ := (dense_compl_singleton (0 : ℂ)).exists_mem_open (hU.preimage hf) hV
  exact ⟨(f t).2,htU,by simpa [f] using ht⟩

end SingleCopyGisin
#print axioms SingleCopyGisin.exists_first_component_nonzero_in_fiber
