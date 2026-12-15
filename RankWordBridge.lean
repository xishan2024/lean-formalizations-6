module

public import WalgateNative
public import RankBorn

@[expose] public section

namespace SingleCopyGisin
open scoped BigOperators

def dimensionsInOrder : {n : ℕ} → (Fin n → ℕ) → List ℕ
  | 0, _ => []
  | _+1, d => d 0 :: dimensionsInOrder (fun i => d i.succ)

def rankWordEquiv : {n : ℕ} → (d : Fin n → ℕ) → Word d ≃ LocalWord (dimensionsInOrder d)
  | 0, _ => ⟨fun _ => (),fun _ i => Fin.elim0 i,
    fun a => funext fun i => Fin.elim0 i,
    fun a => by cases a; rfl⟩
  | _+1, d =>
    let e := rankWordEquiv (fun i => d i.succ)
    { toFun := fun a => (a 0,e (fun i => a i.succ))
      invFun := fun a => Fin.cases a.1 (e.symm a.2)
      left_inv := fun a => funext fun i => Fin.cases rfl
        (fun j => by exact congrFun (e.symm_apply_apply (fun i => a i.succ)) j) i
      right_inv := fun a => by
        apply Prod.ext
        · rfl
        · exact e.apply_symm_apply a.2 }

def rankBasisTuple : {n : ℕ} → (d : Fin n → ℕ) →
    ((i : Fin n) → Basis (d i)) → LocalBasisTuple (dimensionsInOrder d)
  | 0, _, _ => ()
  | _+1, d, B => (B 0,rankBasisTuple (fun i => d i.succ) (fun i => B i.succ))

theorem fixedLocalCoeff_of_rankWords {n : ℕ} (d : Fin n → ℕ)
    (B : (i : Fin n) → Basis (d i)) (a z : Word d) :
    fixedLocalCoeff (rankBasisTuple d B) (rankWordEquiv d a) (rankWordEquiv d z) =
    ∏ i, star ((B i).coef (z i) (a i)) := by
  induction n with
  | zero => simp [fixedLocalCoeff,dimensionsInOrder]
  | succ n ih =>
    rw [Fin.prod_univ_succ]
    change star ((B 0).coef (z 0) (a 0)) * fixedLocalCoeff
      (rankBasisTuple (fun i => d i.succ) (fun i => B i.succ))
      (rankWordEquiv (fun i => d i.succ) (fun i => a i.succ))
      (rankWordEquiv (fun i => d i.succ) (fun i => z i.succ)) = _
    rw [ih]

theorem fixedLocalBorn_of_rankWords {n : ℕ} (d : Fin n → ℕ)
    (s : Word d → ℂ) (B : (i : Fin n) → Basis (d i)) (a : Word d) :
    fixedLocalBorn (fun z => s ((rankWordEquiv d).symm z))
      (rankBasisTuple d B) (rankWordEquiv d a) =
      ‖∑ z : Word d, (∏ i, star ((B i).coef (z i) (a i))) * s z‖^2 := by
  unfold fixedLocalBorn
  rw [← (rankWordEquiv d).sum_comp (fun z => fixedLocalCoeff (rankBasisTuple d B)
      (rankWordEquiv d a) z * s ((rankWordEquiv d).symm z))]
  simp only [Equiv.symm_apply_apply,fixedLocalCoeff_of_rankWords]

theorem tensorInner_of_rankWords {n : ℕ} (d : Fin n → ℕ) (s y : Word d → ℂ) :
    tensorInner (fun z => s ((rankWordEquiv d).symm z)) (fun z => y ((rankWordEquiv d).symm z)) =
      ∑ z, star (s z) * y z := by
  unfold tensorInner
  rw [← (rankWordEquiv d).sum_comp (fun z =>
    star (s ((rankWordEquiv d).symm z)) * y ((rankWordEquiv d).symm z))]
  simp

end SingleCopyGisin
#print axioms SingleCopyGisin.fixedLocalBorn_of_rankWords
#print axioms SingleCopyGisin.tensorInner_of_rankWords
