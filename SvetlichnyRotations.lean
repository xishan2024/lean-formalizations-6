module

public import SvetlichnyPacking
public import SvetlichnyEmpirical

@[expose] public section

namespace SingleCopyGisin.Svetlichny.Rotation
open scoped BigOperators
noncomputable section

abbrev Pair := Fin 2 → ℂ

def act (x y : Pair) : Pair :=
  ![x 0*y 0-x 1*star (y 1),x 0*y 1+x 1*star (y 0)]

theorem assoc (x y z : Pair) : act (act x y) z = act x (act y z) := by
  funext j
  fin_cases j <;> simp [act] <;> ring

theorem norm_act (x y : Pair) : energy (act x y) = energy x * energy y := by
  simp [act,energy,Fin.sum_univ_two,Complex.sq_norm,Complex.normSq_apply]
  ring

def mul (x y : Ray 2) : Ray 2 := ⟨act x.val y.val,by rw [norm_act,x.property,y.property,one_mul]⟩

def D (x y : Ray 2) := gap x.val y.val

theorem refl (x : Ray 2) : D x x = 0 := by simp [D,gap]

theorem symm (x y : Ray 2) : D x y = D y x := by
  unfold D gap
  exact Finset.sum_congr rfl fun _ _ => by rw [norm_sub_rev]

theorem left (u x y : Ray 2) : D (mul u x) (mul u y) = D x y := by
  have h : act u.val x.val - act u.val y.val = act u.val (x.val-y.val) := by
    funext j
    fin_cases j <;> simp [act] <;> ring
  change energy (act u.val x.val - act u.val y.val) = energy (x.val-y.val)
  rw [h,norm_act,u.property,one_mul]

theorem right (u x y : Ray 2) : D (mul x u) (mul y u) = D x y := by
  have h : act x.val u.val - act y.val u.val = act (x.val-y.val) u.val := by
    funext j
    fin_cases j <;> simp [act] <;> ring
  change energy (act x.val u.val - act y.val u.val) = energy (x.val-y.val)
  rw [h,norm_act,u.property,mul_one]

theorem exists_packing {δ : ℝ} (hδ : 0 < δ) : Nonempty (Packing D δ) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (8/δ+1)
  have h : 0 < k := by exact_mod_cast (lt_trans (by positivity) hk : (0:ℝ) < k)
  have hk' : (8:ℝ)/(k:ℝ)^2 < δ := by
    rw [div_lt_iff₀ (by positivity)]
    have ht := (div_lt_iff₀ hδ).mp (show 8/δ < (k:ℝ) by linarith)
    have h₁ : (1:ℝ) ≤ k := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_left (show (k:ℝ) ≤ (k:ℝ)^2 by nlinarith) hδ.le]
  let s := fun x : Ray 2 => fun _ : Fin 3 => fun _ : Fin 1 => x
  refine Packing.exists_of_finite (ray (fun _ => 0)) (fun x => Net.code k (s x)) ?_
  intro x y he
  have hb (i) : ‖x.val i - y.val i‖^2 ≤ (2/(k:ℝ))^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (Net.entry h he 0 0 i) _
  rw [D,gap,Fin.sum_univ_two]
  apply lt_of_le_of_lt (add_le_add (hb 0) (hb 1))
  convert hk' using 1
  ring

variable {R : Type} [Fintype R] {S : R → Vec → Prop} {L δ : ℝ}

def response (F : Tests S) (i : R) (x : Ray 2) := F.f i (spin x.val)

theorem response_bound (F : Tests S) (hr : F.Regular L) (i : R) (x y : Ray 2) :
    (response F i x - response F i y)^2 ≤ 4*L*D x y := by
  have h := hr.2 i _ _ (spin_unit x.val) (spin_unit y.val)
  have hh := spin_dist x.val y.val
  rw [x.property,y.property] at hh
  unfold response D
  linarith [mul_le_mul_of_nonneg_left hh (zero_le_one.trans hr.1)]

def average (F : Tests S) (P : Packing D δ) (i : R) :=
  let _ : Nonempty P.points := P.nonempty.to_subtype
  (Distribution.uniform P.points).mean (fun x => response F i x)

theorem invariant (F : Tests S) (hr : F.Regular L) (P : Packing D δ) (hδ : 0 < δ)
    {η : ℝ} (hη : 0 ≤ η) (hb : 4*L*δ ≤ η^2) (i : R)
    (f : Ray 2 → Ray 2) (hf : ∀ x y, D (f x) (f y) = D x y) :
    let _ : Nonempty P.points := P.nonempty.to_subtype
    |(Distribution.uniform P.points).mean (fun x => response F i (f x)) - average F P i| ≤ η := by
  let _ : Nonempty P.points := P.nonempty.to_subtype
  obtain ⟨e,he⟩ := P.permute symm refl hδ f hf
  have ha : average F P i =
      (Distribution.uniform P.points).mean (fun x => response F i (e x)) := by
    unfold average Distribution.mean
    simp only [Distribution.uniform]
    exact (Equiv.sum_comp e (fun x : P.points => 1/(Fintype.card P.points:ℝ) * response F i x)).symm
  rw [ha]
  apply Distribution.mean_lipschitz
  intro x
  apply abs_le_of_sq_le_sq _ hη
  have hl : 0 ≤ L := zero_le_one.trans hr.1
  exact (response_bound F hr i _ _).trans ((mul_le_mul_of_nonneg_left (he x).le
    (by positivity)).trans hb)

end
end SingleCopyGisin.Svetlichny.Rotation
