module

public import SvetlichnySphere

@[expose] public section

namespace SingleCopyGisin.Svetlichny.Sphere
open scoped BigOperators
noncomputable section

def pole : Sphere := ⟨![0,0,1],by simp [dot,Fin.sum_univ_three]⟩

theorem packing {a : ℝ} (ha : 0 < a) : Nonempty (Packing square a) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (6/a+1)
  have h : 0 < k := by exact_mod_cast (lt_trans (by positivity) hk : (0:ℝ) < k)
  refine Packing.exists_of_finite pole (tag k) fun _ _ he => (tag_distance h he).trans_lt ?_
  rw [div_lt_iff₀ (by positivity)]
  have ht := (div_lt_iff₀ ha).mp (show 6/a < (k:ℝ) by linarith)
  have h₁ : (1:ℝ) ≤ k := by exact_mod_cast h
  nlinarith [mul_le_mul_of_nonneg_left (show (k:ℝ) ≤ (k:ℝ)^2 by nlinarith) ha.le]

theorem dot_scale (x y : Vec) (c : ℝ) : dot x (fun i => y i/c) = dot x y / c := by
  simp only [dot,Finset.sum_div,mul_div_assoc]

def normalize (v : Vec) (h : 0 < dot v v) : Sphere :=
  ⟨fun i => v i / Real.sqrt (dot v v),by
    simp only [dot,div_mul_div_comm,← Finset.sum_div]
    change dot v v / (Real.sqrt (dot v v)*Real.sqrt (dot v v)) = 1
    rw [← sq,Real.sq_sqrt h.le,div_self h.ne']⟩

theorem perpendicular (x y : Sphere) : ∃ w : Sphere, dot x.val w.val = 0 ∧ dot y.val w.val = 0 := by
  let T := fun v : Vec => ![dot x.val v,dot y.val v]
  let F : Vec →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := T
      map_add' := by
        intro a b
        funext i
        fin_cases i <;> simp [T,dot,mul_add,Finset.sum_add_distrib]
      map_smul' := by
        intro c a
        funext i
        fin_cases i <;> simp [T,dot,Fin.sum_univ_three] <;> ring }
  have hn : ¬ Function.Injective F := by
    intro hi
    have h := LinearMap.finrank_le_finrank_of_injective hi
    simp [Vec] at h
  obtain ⟨v,hv,hv'⟩ := (show ∃ v, F v = 0 ∧ v ≠ 0 by
    by_contra! h
    exact hn (injective_iff_map_eq_zero F |>.mpr h))
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv'
  have hp : 0 < dot v v := Finset.sum_pos' (fun j _ => mul_self_nonneg _)
    ⟨i,Finset.mem_univ _,mul_self_pos.mpr hi⟩
  refine ⟨normalize v hp,?_,?_⟩
  · exact (dot_scale _ _ _).trans (by rw [show dot x.val v = 0 from congrFun hv 0,zero_div])
  · exact (dot_scale _ _ _).trans (by rw [show dot y.val v = 0 from congrFun hv 1,zero_div])

theorem middle (x y : Sphere) : ∃ z, square x z ≤ square x y/2 ∧ square y z ≤ square x y/2 := by
  let v := fun i => x.val i + y.val i
  have hx := x.property
  have hy := y.property
  have h : dot v v = 2+2*dot x.val y.val := by
    simp only [v,dot,Fin.sum_univ_three] at *
    linarith
  by_cases hp : 0 < dot v v
  · have h₁ : dot x.val v = dot v v / 2 := by
      simp only [v,dot,Fin.sum_univ_three] at *
      linarith
    have h₂ : dot y.val v = dot v v / 2 := by
      simp only [v,dot,Fin.sum_univ_three] at *
      linarith
    have hb : Real.sqrt (dot v v) ≤ 2 := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by norm_num,by linarith [dot_le_one _ _ hx hy]⟩
    have hs := Real.sqrt_pos.mpr hp
    have hk : dot v v / 2 / Real.sqrt (dot v v) = Real.sqrt (dot v v)/2 := by
      field_simp
      rw [Real.sq_sqrt hp.le]
    have ht : dot v v ≤ 2*Real.sqrt (dot v v) := by
      nlinarith [Real.sq_sqrt hp.le]
    refine ⟨normalize v hp,?_,?_⟩ <;>
      rw [inner,inner,normalize,dot_scale] <;> first | rw [h₁,hk]; linarith | rw [h₂,hk]; linarith
  obtain ⟨w,h₁,h₂⟩ := perpendicular x y
  refine ⟨w,?_,?_⟩ <;> rw [inner,inner] <;> linarith

variable {a : ℝ} (P : Packing square a)

def edge (i j : P.points) := square i.val j.val ≤ 16*a

theorem connected (ha : 0 < a) (i j : P.points) : Relation.ReflTransGen (edge P) i j := by
  classical
  let s := Finset.univ.filter fun p : P.points × P.points => ¬ Relation.ReflTransGen (edge P) p.1 p.2
  by_contra hn
  have hs : s.Nonempty := ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩⟩
  obtain ⟨⟨p,q⟩,hp,hmin⟩ := Finset.exists_min_image s (fun z => square z.1.val z.2.val) hs
  have hbad := (Finset.mem_filter.mp hp).2
  have hfar : 16*a < square p.val q.val := lt_of_not_ge (fun h => hbad (.single h))
  obtain ⟨z,hz,hz'⟩ := middle p.val q.val
  obtain ⟨k,hk⟩ := P.covers symm refl ha z
  have hless (x : Sphere) (hx : square x z ≤ square p.val q.val/2) :
      square x k.val < square p.val q.val := by
    have h : square x k.val ≤ 3/2*square x z + 3*square z k.val := by
      have he : 0 ≤ ∑ i, (x.val i - z.val i - 2*(z.val i-k.val.val i))^2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      simp only [square,distSq,Fin.sum_univ_three] at *
      linarith
    linarith
  have hg (x y : P.points) (h : square x.val y.val < square p.val q.val) :
      Relation.ReflTransGen (edge P) x y := by
    by_contra h'
    exact h.not_ge (hmin (x,y) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h'⟩))
  exact hbad ((hg p k (hless _ hz)).trans (hg k q (by rw [symm]; exact hless _ hz')))

end
end SingleCopyGisin.Svetlichny.Sphere
