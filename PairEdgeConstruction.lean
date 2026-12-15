module

public import QubitSchmidt

@[expose] public section

namespace SingleCopyGisin
open scoped BigOperators
variable {n : ℕ}

namespace QubitOpen

def pairFrame (e : QubitOpen n) (j : Fin n) (hj : e.active ≠ j) : QubitFrame n :=
  ⟨e.active,j,hj,e.input,e.outcome⟩

theorem old_matches_pairFrame (e : QubitOpen n) (j : Fin n) (hj : e.active ≠ j) (U : Basis 2) :
    ((e.pairFrame j hj).event U (e.input j) (e.outcome j)).Matches e := by
  refine ⟨rfl,?_,?_⟩
  · intro i hi
    change i ≠ e.active at hi
    change replaceSite (replaceSite e.input e.active U) j (e.input j) i = e.input i
    by_cases h : i = j
    · subst i; simp
    · simp [h,hi]
  · intro i hi
    change i ≠ e.active at hi
    change replaceSite (replaceSite e.outcome e.active 0) j (e.outcome j) i = e.outcome i
    by_cases h : i = j
    · subst i; simp
    · simp [h,hi]

theorem extend_of_chart (ψ : QubitState n) (e : QubitOpen n) (j : Fin n) (hj : e.active ≠ j)
    (S : PairSchmidtChart (e.pairFrame j hj) (born ψ)) :
    Nonempty (PhysicalChainEdge ψ e S.canonicalEvent j) ∧
    Nonempty (PhysicalChainEdge ψ e S.rotatedEvent j) := by
  have H := e.old_matches_pairFrame j hj S.left
  exact ⟨⟨⟨_,rfl,rfl,S,H,Or.inl ⟨rfl,fun _ _ => rfl,fun _ _ => rfl⟩⟩⟩,
    ⟨⟨_,rfl,rfl,S,H,Or.inr ⟨rfl,fun _ _ => rfl,fun _ _ => rfl⟩⟩⟩⟩

/-- From one actual nonzero determinant, either endpoint party may be
    carried forward as the open party. Repeated use still requires a
    compatible sequence of determinant witnesses, the geometric step. -/
theorem extend_of_pair_nonzero_det (ψ : QubitState n) (e : QubitOpen n) (j : Fin n)
    (hj : e.active ≠ j)
    (det : Matrix.det (fun a b => (e.pairFrame j hj).pairAmplitude ψ
      (computationalBasis 2) (computationalBasis 2) a b) ≠ 0) :
    ∃ u v : QubitOpen n,
      u.active = e.active ∧ v.active = j ∧
      Nonempty (PhysicalChainEdge ψ e u j) ∧ Nonempty (PhysicalChainEdge ψ e v j) := by
  obtain ⟨S⟩ := (e.pairFrame j hj).nonempty_chart_of_det ψ det
  obtain ⟨hU,hV⟩ := e.extend_of_chart ψ j hj S
  exact ⟨S.canonicalEvent,S.rotatedEvent,rfl,rfl,hU,hV⟩

end QubitOpen
end SingleCopyGisin

#print axioms SingleCopyGisin.QubitOpen.extend_of_pair_nonzero_det
