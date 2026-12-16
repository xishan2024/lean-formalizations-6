module
public import PrivateTimeOrderedModel
public import RankReindexNS

@[expose] public section
namespace SingleCopyGisin.TimeOrdered
open scoped BigOperators
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {X A : I → Type} [∀ i, Fintype (A i)]

def Order.map (e : J ≃ I) (o : Order J) : Order I where
  observers := o.observers.map e
  nodup := o.nodup.map e.injective
  complete i := List.mem_map.mpr ⟨e.symm i,o.complete _,e.apply_symm_apply i⟩

theorem Order.map_prefix (e : J ≃ I) (o : Order J) (k : ℕ) :
    (o.map e).prefix k = (o.prefix k).map e.toEmbedding := by
  unfold Order.prefix Order.map
  rw [← List.map_take]
  ext i
  simp only [Finset.mem_map, List.mem_toFinset, List.mem_map, Equiv.toEmbedding_apply]

theorem reindex_marg (p : Config X → Config A → ℝ) (e : J ≃ I)
    (S : Finset J) (x : Config (fun j : J => X (e j))) (b : (j : S) → A (e j)) :
    marg S (fun y a => p (reindexConfig X e y) (reindexConfig A e a)) x b =
    marg (S.map e.toEmbedding) p (reindexConfig X e x)
      (Equiv.piCongrLeft (fun j : (↑(S.map e.toEmbedding) : Type) => A j.val) (reindexSubset e S) b) := by
  classical
  unfold marg
  rw [← (reindexConfig A e).sum_comp]
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  apply propext
  let R := Equiv.piCongrLeft (fun j : (↑(S.map e.toEmbedding) : Type) => A j.val) (reindexSubset e S)
  have ha : restrict (S.map e.toEmbedding) (reindexConfig A e a) = R (restrict S a) := by
    funext j
    obtain ⟨k,rfl⟩ := (reindexSubset e S).surjective j
    exact (Equiv.piCongrLeft_apply_apply A e a k.val).trans
      (Equiv.piCongrLeft_apply_apply (fun j : (↑(S.map e.toEmbedding) : Type) => A j.val)
        (reindexSubset e S) (restrict S a) k).symm
  rw [ha]
  exact R.injective.eq_iff.symm

def OrderedBox.reindexParties (e : J ≃ I) (o : Order J) (q : OrderedBox (o.map e) X A) :
    OrderedBox o (fun j : J => X (e j)) (fun j : J => A (e j)) where
  prob x a := q.prob (reindexConfig X e x) (reindexConfig A e a)
  nonneg _ _ := q.nonneg _ _
  total x := (reindexConfig A e).sum_comp _ |>.trans (q.total _)
  causal := by
    intro k x y b hxy
    rw [reindex_marg,reindex_marg]
    have H (S : Finset I) (hS : (o.map e).prefix k = S)
        (bb : (j : S) → A j)
        (he : restrict S (reindexConfig X e x) = restrict S (reindexConfig X e y)) :
        marg S q.prob (reindexConfig X e x) bb = marg S q.prob (reindexConfig X e y) bb := by
      subst S
      exact q.causal k _ _ _ he
    exact H _ (Order.map_prefix e o k) _ ((restrict_reindex_eq_iff X e _ x y).mpr hxy)

theorem Order.map_map {K : Type} [Fintype K] [DecidableEq K]
    (e : J ≃ I) (f : I ≃ K) (o : Order J) :
    (o.map e).map f = o.map (e.trans f) := by
  cases o
  simp only [Order.map, List.map_map]
  rfl


def cutReindexEquiv (e : J ≃ I) : Cut I ≃ Cut J where
  toFun := pullCut e
  invFun := pullCut e.symm
  left_inv c := by
    apply Subtype.ext
    ext i
    change i ∈ pullSet e.symm (pullSet e c.val) ↔ i ∈ c.val
    rw [mem_pullSet,mem_pullSet,e.apply_symm_apply]
  right_inv c := by
    apply Subtype.ext
    ext j
    change j ∈ pullSet e (pullSet e.symm c.val) ↔ j ∈ c.val
    rw [mem_pullSet,mem_pullSet,e.symm_apply_apply]

private theorem liftLeft_reindex (D : I → Type) (e : J ≃ I) (c : Cut I)
    (x : Config (fun j : J => D (e j))) :
    reindexConfig (fun j : c.val => D j.val) (liftCutLeft e c) (restrict (pullCut e c).val x) =
    restrict c.val (reindexConfig D e x) := by
  funext i
  obtain ⟨j,rfl⟩ := (liftCutLeft e c).surjective i
  erw [reindexConfig,Equiv.piCongrLeft_apply_apply]
  change x j.val = Equiv.piCongrLeft D e x (e j.val)
  rw [Equiv.piCongrLeft_apply_apply]

private theorem liftRight_reindex (D : I → Type) (e : J ≃ I) (c : Cut I)
    (x : Config (fun j : J => D (e j))) :
    reindexConfig (fun j : (c.valᶜ : Finset I) => D j.val) (liftCutRight e c)
      (restrict (pullCut e c).valᶜ x) = restrict c.valᶜ (reindexConfig D e x) := by
  funext i
  obtain ⟨j,rfl⟩ := (liftCutRight e c).surjective i
  erw [reindexConfig,Equiv.piCongrLeft_apply_apply]
  change x j.val = Equiv.piCongrLeft D e x (e j.val)
  rw [Equiv.piCongrLeft_apply_apply]

def OrderedComponent.reindexParties {c : Cut I} (e : J ≃ I)
    (o : LeftOrder (pullCut e c)) (t : RightOrder (pullCut e c))
    (q : OrderedComponent c (o.map (liftCutLeft e c)) (t.map (liftCutRight e c)) X A) :
    OrderedComponent (pullCut e c) o t (fun j : J => X (e j)) (fun j : J => A (e j)) :=
  ⟨q.left.reindexParties (liftCutLeft e c) o,q.right.reindexParties (liftCutRight e c) t⟩

theorem OrderedComponent.reindexParties_prob {c : Cut I} (e : J ≃ I)
    (o : LeftOrder (pullCut e c)) (t : RightOrder (pullCut e c))
    (q : OrderedComponent c (o.map (liftCutLeft e c)) (t.map (liftCutRight e c)) X A)
    (x : Config (fun j : J => X (e j))) (a : Config (fun j : J => A (e j))) :
    (q.reindexParties e o t).prob x a = q.prob (reindexConfig X e x) (reindexConfig A e a) := by
  unfold OrderedComponent.prob OrderedComponent.reindexParties OrderedBox.reindexParties
  dsimp only
  rw [liftLeft_reindex,liftLeft_reindex,liftRight_reindex,liftRight_reindex]

def OrderedCutDecomposition.reindexParties {P : Config X → Config A → ℝ}
    {c : Cut I} (e : J ≃ I) (o : LeftOrder (pullCut e c)) (t : RightOrder (pullCut e c))
    (M : OrderedCutDecomposition c (o.map (liftCutLeft e c)) (t.map (liftCutRight e c)) P) :
    OrderedCutDecomposition (pullCut e c) o t
      (fun x a => P (reindexConfig X e x) (reindexConfig A e a)) where
  count := M.count
  weight := M.weight
  weight_nonneg := M.weight_nonneg
  component := fun k => (M.component k).reindexParties e o t
  represents x a := by
    simpa only [OrderedComponent.reindexParties_prob] using
      M.represents (reindexConfig X e x) (reindexConfig A e a)

def OrderInvariantK2.reindexParties {P : Config X → Config A → ℝ}
    (M : OrderInvariantK2 P) (e : J ≃ I) :
    OrderInvariantK2 (fun x a => P (reindexConfig X e x) (reindexConfig A e a)) := by
  let E := cutReindexEquiv e
  let Q (c : Cut J) (x : Config (fun j => X (e j))) (a : Config (fun j => A (e j))) :=
    M.contribution (E.symm c) (reindexConfig X e x) (reindexConfig A e a)
  let W (c : Cut J) := M.mass (E.symm c)
  have H0 (c : Cut I) :
      ∀ (o : LeftOrder (E c)) (t : RightOrder (E c)),
        {D : OrderedCutDecomposition (E c) o t (Q (E c)) // ∑ j, D.weight j = W (E c)} := by
    intro o t
    have hc : E.symm (E c) = c := E.symm_apply_apply c
    change LeftOrder (pullCut e c) at o
    change RightOrder (pullCut e c) at t
    let D := M.ordered c (o.map (liftCutLeft e c)) (t.map (liftCutRight e c))
    have hQ : Q (E c) = fun x a => M.contribution c
        (reindexConfig X e x) (reindexConfig A e a) := by simp [Q,hc]
    have HW : ∑ j, D.weight j = W (E c) := by
      simpa only [W,hc] using M.ordered_mass c (o.map (liftCutLeft e c)) (t.map (liftCutRight e c))
    rw [hQ]
    exact ⟨D.reindexParties e o t,HW⟩
  have H (c : Cut J) :
      ∀ (o : LeftOrder c) (t : RightOrder c),
        {D : OrderedCutDecomposition c o t (Q c) // ∑ j, D.weight j = W c} := by
    rw [← E.apply_symm_apply c]
    exact H0 _
  refine {
    contribution := Q
    mass := W
    mass_total := (E.symm.sum_comp M.mass).trans M.mass_total
    ordered := fun c o t => (H c o t).val
    ordered_mass := fun c o t => (H c o t).property
    represents := fun x a => ?_ }
  rw [M.represents]
  exact (E.symm.sum_comp (fun c =>
    M.contribution c (reindexConfig X e x) (reindexConfig A e a))).symm

#print axioms OrderInvariantK2.reindexParties
end SingleCopyGisin.TimeOrdered
