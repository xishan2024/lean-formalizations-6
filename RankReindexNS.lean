module

public import RankRelabel

@[expose] public section

namespace SingleCopyGisin
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {X A : I → Type} [∀ i, Fintype (A i)]

def pullSet (e : J ≃ I) (S : Finset I) : Finset J := S.map e.symm.toEmbedding

theorem mem_pullSet (e : J ≃ I) (S : Finset I) (j : J) :
    j ∈ pullSet e S ↔ e j ∈ S := by
  unfold pullSet
  simpa using (Finset.mem_map' e.symm.toEmbedding (s := S) (a := e j))

def pullCut (e : J ≃ I) (c : Cut I) : Cut J :=
  ⟨pullSet e c.val,c.property.1.map,fun h => c.property.2 (Finset.eq_univ_of_forall fun i =>
      (mem_pullSet e c.val (e.symm i)).mp (h ▸ Finset.mem_univ _) |> fun H => e.apply_symm_apply i ▸ H)⟩

def liftCutLeft (e : J ≃ I) (c : Cut I) :
    (↑(pullCut e c).val : Type) ≃ (↑c.val : Type) :=
  ⟨fun j => ⟨e j.val,(mem_pullSet e c.val j.val).mp j.property⟩,
   fun i => ⟨e.symm i.val,(mem_pullSet e c.val (e.symm i.val)).mpr (by simpa using i.property)⟩,
   fun j => Subtype.ext (e.symm_apply_apply j.val),
   fun i => Subtype.ext (e.apply_symm_apply i.val)⟩

def liftCutRight (e : J ≃ I) (c : Cut I) :
    (↑((pullCut e c).valᶜ : Finset J) : Type) ≃ (↑(c.valᶜ : Finset I) : Type) :=
  ⟨fun j => ⟨e j.val,Finset.mem_compl.mpr fun H =>
      Finset.mem_compl.mp j.property ((mem_pullSet e c.val j.val).mpr H)⟩,
   fun i => ⟨e.symm i.val,Finset.mem_compl.mpr fun H =>
      Finset.mem_compl.mp i.property (by simpa using (mem_pullSet e c.val (e.symm i.val)).mp H)⟩,
   fun j => Subtype.ext (e.symm_apply_apply j.val),
   fun i => Subtype.ext (e.apply_symm_apply i.val)⟩

private theorem liftCutLeft_reindex (D : I → Type) (e : J ≃ I) (c : Cut I)
    (x : Config (fun j : J => D (e j))) :
    reindexConfig (fun j : c.val => D j.val) (liftCutLeft e c) (restrict (pullCut e c).val x) =
    restrict c.val (reindexConfig D e x) := by
  funext i
  obtain ⟨j,rfl⟩ := (liftCutLeft e c).surjective i
  erw [reindexConfig,Equiv.piCongrLeft_apply_apply]
  change x j.val = Equiv.piCongrLeft D e x (e j.val)
  rw [Equiv.piCongrLeft_apply_apply]

private theorem liftCutRight_reindex (D : I → Type) (e : J ≃ I) (c : Cut I)
    (x : Config (fun j : J => D (e j))) :
    reindexConfig (fun j : (c.valᶜ : Finset I) => D j.val) (liftCutRight e c)
      (restrict (pullCut e c).valᶜ x) = restrict c.valᶜ (reindexConfig D e x) := by
  funext i
  obtain ⟨j,rfl⟩ := (liftCutRight e c).surjective i
  erw [reindexConfig,Equiv.piCongrLeft_apply_apply]
  change x j.val = Equiv.piCongrLeft D e x (e j.val)
  rw [Equiv.piCongrLeft_apply_apply]

def Component.reindexParties {c : Cut I} (q : Component X A c) (e : J ≃ I) :
    Component (fun j : J => X (e j)) (fun j : J => A (e j)) (pullCut e c) :=
  ⟨q.left.reindexParties (liftCutLeft e c),q.right.reindexParties (liftCutRight e c)⟩

private theorem Component.reindexParties_prob {c : Cut I} (q : Component X A c) (e : J ≃ I)
    (x : Config (fun j : J => X (e j))) (a : Config (fun j : J => A (e j))) :
    (q.reindexParties e).prob x a = q.prob (reindexConfig X e x) (reindexConfig A e a) := by
  unfold Component.prob Component.reindexParties Box.reindexParties
  dsimp only
  rw [liftCutLeft_reindex,liftCutLeft_reindex,liftCutRight_reindex,liftCutRight_reindex]

def NS2.reindexParties {P : Config X → Config A → ℝ} (h : NS2 P) (e : J ≃ I) :
    NS2 (fun x a => P (reindexConfig X e x) (reindexConfig A e a)) where
  count := h.count
  cut j := pullCut e (h.cut j)
  weight := h.weight
  weight_nonneg := h.weight_nonneg
  weight_total := h.weight_total
  box j := (h.box j).reindexParties e
  decomposes x a := by
    simp_rw [Component.reindexParties_prob]
    exact h.decomposes _ _

end SingleCopyGisin
#print axioms SingleCopyGisin.NS2.reindexParties
