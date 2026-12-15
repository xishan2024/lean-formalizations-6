module

public import SvetlichnyTransport
public import Mathlib.Analysis.Convex.Caratheodory

@[expose] public section

namespace SingleCopyGisin.Svetlichny
open scoped BigOperators
noncomputable section

variable {X Y A B : Type} [Fintype A] [Fintype B]

namespace Ensemble

def supp (M : Ensemble A) := Finset.univ.filter fun a => 0 < M.p a

theorem mem_supp (M : Ensemble A) (a : A) : a ∈ M.supp ↔ 0 < M.p a := by simp [supp]

theorem exists_pos (M : Ensemble A) : ∃ a, 0 < M.p a := by
  by_contra! h
  have hz := Finset.sum_nonpos (s := Finset.univ) fun i _ => h i
  linarith [M.total]

theorem dependence (M : Ensemble A) (hc : 4 < M.supp.card) :
    ∃ f : A → ℝ, (∀ a, f a ≠ 0 → 0 < M.p a) ∧ (∑ a, f a = 0) ∧
      (∀ j, ∑ a, f a * M.t a j = 0) ∧ ∃ a, f a ≠ 0 := by
  classical
  let v (i : M.supp) : Fin 4 → ℝ := Fin.cons (α := fun _ : Fin 4 => ℝ) 1 (M.t i)
  have hn : ¬ LinearIndependent ℝ v := by
    intro h
    have he := h.fintype_card_le_finrank
    rw [Module.finrank_pi,Fintype.card_fin,Fintype.card_coe] at he
    exact hc.not_ge he
  obtain ⟨g,hg,i,hi⟩ := Fintype.not_linearIndependent_iff.mp hn
  let f (a : A) := if ha : a ∈ M.supp then g ⟨a,ha⟩ else 0
  have he (j : Fin 4) (q : A → ℝ) (h : ∀ a : M.supp, q a = v a j) :
      ∑ a, f a * q a = 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ M.supp) (f := fun a => f a * q a)
      (by intro a _ ha; simp [f,ha]),← Finset.sum_coe_sort]
    have ej := congrFun hg j
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at ej
    refine Eq.trans (Finset.sum_congr rfl ?_) ej
    intro a _
    simp [f,a.property,h a]
  refine ⟨f,?_,?_,?_,i,?_⟩
  · intro a ha
    rw [← M.mem_supp]
    by_contra hn
    simp [f,hn] at ha
  · simpa using he 0 (fun _ => 1) (by intro a; rfl)
  · intro j
    exact he j.succ (fun a => M.t a j) (by intro a; rfl)
  · simpa [f,i.property] using hi

theorem slide (M : Ensemble A) (f : A → ℝ) (hs : ∀ a, f a ≠ 0 → 0 < M.p a)
    (hf : ∑ a, f a = 0) (hm : ∀ j, ∑ a, f a * M.t a j = 0) (hp : ∃ a, 0 < f a) :
    ∃ (s : ℝ) (N : Ensemble A), 0 < s ∧ N.t = M.t ∧ N.supp.card < M.supp.card ∧
      ∀ a, N.p a = M.p a - s*f a := by
  classical
  let S := Finset.univ.filter (fun a => 0 < f a)
  have hS : S.Nonempty := by
    obtain ⟨i,hi⟩ := hp
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  obtain ⟨a,ha,he⟩ := Finset.exists_min_image S (fun i => M.p i / f i) hS
  have hfa := (Finset.mem_filter.mp ha).2
  let s := M.p a / f a
  have hpos : 0 < s := div_pos (hs a hfa.ne') hfa
  have hnn (i : A) : 0 ≤ M.p i - s*f i := by
    by_cases h : 0 < f i
    · exact sub_nonneg.mpr ((le_div_iff₀ h).mp (he i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)))
    exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos hpos.le (le_of_not_gt h)).trans (M.nonneg i))
  let N : Ensemble A := {
    p := fun i => M.p i - s*f i
    t := M.t
    nonneg := hnn
    total := by rw [Finset.sum_sub_distrib,← Finset.mul_sum,hf,M.total,mul_zero,sub_zero]
    unit := M.unit
    mean := by
      intro j
      simp only [sub_mul,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum,M.mean,hm,
        mul_zero,sub_zero] }
  refine ⟨s,N,hpos,rfl,Finset.card_lt_card ⟨?_,?_⟩,fun _ => rfl⟩
  · intro b hb
    rw [mem_supp] at *
    by_cases h : f b = 0
    · simpa [N,h] using hb
    exact hs b h
  · intro h
    have e := (N.mem_supp a).mp (h ((M.mem_supp a).mpr (hs a hfa.ne')))
    simp [N,s,hfa.ne'] at e

theorem signed_pos (f : A → ℝ) (hf : ∑ a, f a = 0) (hn : ∃ a, f a ≠ 0) :
    ∃ a, 0 < f a := by
  by_contra! h
  obtain ⟨a,ha⟩ := hn
  exact ha ((Finset.sum_eq_zero_iff_of_nonpos (fun i _ => h i)).mp hf a (Finset.mem_univ _))

theorem split (M : Ensemble A) (hc : 4 < M.supp.card) :
    ∃ (N P : Ensemble A) (p q : ℝ), 0 ≤ p ∧ 0 ≤ q ∧ p+q = 1 ∧
      N.t = M.t ∧ P.t = M.t ∧ N.supp.card < M.supp.card ∧ P.supp.card < M.supp.card ∧
      ∀ a, M.p a = p*N.p a + q*P.p a := by
  obtain ⟨f,hs,hf,hm,hn⟩ := M.dependence hc
  obtain ⟨s,N,hsp,hN,hcN,heN⟩ := M.slide f hs hf hm (signed_pos f hf hn)
  have hm' : ∀ j, ∑ a, -f a * M.t a j = 0 := by simp [neg_mul,Finset.sum_neg_distrib,hm]
  have hf' : ∑ a, -f a = 0 := by simp [Finset.sum_neg_distrib,hf]
  obtain ⟨t,P,htp,hP,hcP,heP⟩ := M.slide (fun a => -f a)
    (fun a h => hs a (by simpa using h)) hf' hm'
    (signed_pos _ hf' (by simpa using hn))
  refine ⟨N,P,t/(s+t),s/(s+t),by positivity,by positivity,?_,hN,hP,hcN,hcP,?_⟩
  · field_simp
    ring
  · intro a
    rw [heN,heP]
    field_simp
    ring

def compactify (M : Ensemble A) (a₀ : A) : Ensemble A where
  p := M.p
  t a := if 0 < M.p a then M.t a else M.t a₀
  nonneg := M.nonneg
  total := M.total
  unit a := by split <;> apply M.unit
  mean j := by
    refine Eq.trans (Finset.sum_congr rfl ?_) (M.mean j)
    intro a _
    by_cases h : 0 < M.p a
    · rw [ite_eq_left h]
    · have he := le_antisymm (le_of_not_gt h) (M.nonneg a)
      simp [he]

theorem compact_range (M : Ensemble A) (a₀ : A) (h₀ : 0 < M.p a₀) :
    Set.range (M.compactify a₀).t ⊆ M.t '' (M.supp : Set A) := by
  rintro _ ⟨a,rfl⟩
  by_cases h : 0 < M.p a
  · exact ⟨a,(M.mem_supp a).mpr h,by simp [compactify,h]⟩
  · exact ⟨a₀,(M.mem_supp a₀).mpr h₀,by simp [compactify,h]⟩

end Ensemble

theorem Local.mix {P Q R : Table X Y A B} (hP : Local P) (hQ : Local Q)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (ht : p + q = 1)
    (he : ∀ x y a b, R x y a b = p * P x y a b + q * Q x y a b) : Local R := by
  obtain ⟨F⟩ := hP
  obtain ⟨G⟩ := hQ
  refine local_of_sum (Sum.elim (fun i => p * F.weight i) (fun j => q * G.weight j)) ?_ ?_
    (Sum.elim F.left G.left) (Sum.elim F.right G.right) ?_
  · rintro (i|j)
    · exact mul_nonneg hp (F.nonneg i)
    · exact mul_nonneg hq (G.nonneg j)
  · simpa only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,← Finset.mul_sum,
      F.total,G.total,mul_one] using ht
  · intro x y a b
    simp only [he,F.decomposes,G.decomposes,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
      Finset.mul_sum,mul_assoc]

variable [Fintype X]

def count (M : X → Ensemble A) := ∑ x, (M x).supp.card

theorem count_drop (M : X → Ensemble A) [DecidableEq X] (x : X) (N : Ensemble A)
    (h : N.supp.card < (M x).supp.card) : count (Function.update M x N) < count M := by
  refine Finset.sum_lt_sum ?_ ⟨x,Finset.mem_univ _,?_⟩
  · intro y _
    by_cases hy : y = x
    · subst y; simpa using h.le
    · simp [Function.update_of_ne hy]
  · simpa using h

theorem four_suffices (N : Y → Ensemble B)
    (h : ∀ M : X → Ensemble A, (∀ x, ((M x).supp.card ≤ 4)) → Local (law M N)) :
    ∀ M : X → Ensemble A, Local (law M N) := by
  classical
  intro M
  induction M using WellFounded.induction (measure (count (X := X) (A := A))).wf with
  | h M ih =>
    by_cases he : ∀ x, (M x).supp.card ≤ 4
    · exact h M he
    push Not at he
    obtain ⟨x,hx⟩ := he
    obtain ⟨F,G,p,q,hp,hq,ht,hf,hg,hc,hd,hm⟩ := (M x).split hx
    refine (ih _ (count_drop M x F hc)).mix (ih _ (count_drop M x G hd)) hp hq ht ?_
    intro s y a b
    by_cases hs : s = x
    · subst s
      simp only [law,Function.update_self,hf,hg,hm]
      ring
    · simp only [Function.update_of_ne hs,law]
      linear_combination -(M s).p a * (N y).p b * kernel ((M s).t a) ((N y).t b) * ht

end
end SingleCopyGisin.Svetlichny
