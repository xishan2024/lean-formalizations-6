module
public import PrivateFourPartyTargetLogic
@[expose] public section
namespace SingleCopyGisin.Svetlichny.PrivateFourParty
open Sphere
noncomputable section
variable {I : Type} [Fintype I] [Nonempty I]

abbrev CapTest (I : Type) := (I × Fin 4) ⊕ (I × I × Fin 4)
def capTest (f : I → Vec → ℝ) (z : I → I → Fin 4 → Sphere) (r : I → I → ℝ) :
    CapTest I → Vec → ℝ
  | .inl (i,k) => Fin.cases (f i) (fun j v => f i v * ((1+v j)/2)) k
  | .inr (i,j,k) => reservedBump f z r i j k

theorem capTest_range (f : I → Vec → ℝ) (z : I → I → Fin 4 → Sphere) (r : I → I → ℝ)
    (hf : ∀ i (v : Sphere), f i v.val ∈ Set.Icc (0:ℝ) 1) (hr : ∀ i j, 0 < r i j) :
    ∀ k v, dot v v = 1 → 0 ≤ capTest f z r k v ∧ capTest f z r k v ≤ 1 := by
  intro k v hv
  let x : Sphere := ⟨v,hv⟩
  rcases k with ⟨i,k⟩|⟨i,j,k⟩
  · refine Fin.cases ?_ (fun j => ?_) k
    · exact hf i x
    · change 0 ≤ f i v * ((1+v j)/2) ∧ f i v * ((1+v j)/2) ≤ 1
      have hc := abs_le.mp (Sphere.coord x j)
      exact ⟨mul_nonneg (hf i x).1 (by linarith [hc.1]),
        (mul_le_of_le_one_right (hf i x).1 (by linarith [hc.2])).trans (hf i x).2⟩
  · change 0 ≤ reservedBump f z r i j k v ∧ reservedBump f z r i j k v ≤ 1
    have h0 (l : I) : 0 ≤ f l v := (hf l x).1
    refine ⟨reservedBump_nonneg f z r v h0 i j k,?_⟩
    calc
      _ ≤ ∑ l : Fin 4, reservedBump f z r i j l v :=
        Finset.single_le_sum (fun l _ => reservedBump_nonneg f z r v h0 i j l) (Finset.mem_univ k)
      _ ≤ ∑ b : I, ∑ l : Fin 4, reservedBump f z r i b l v :=
        Finset.single_le_sum (fun b _ => Finset.sum_nonneg fun l _ => reservedBump_nonneg f z r v h0 i b l)
          (Finset.mem_univ j)
      _ ≤ f i v := reservedBump_fits f z r x h0 hr i
      _ ≤ 1 := (hf i x).2

theorem capTest_lip_point (f : I → Vec → ℝ) (z : I → I → Fin 4 → Sphere) (r : I → I → ℝ)
    (hf : ∀ i (v : Sphere), f i v.val ∈ Set.Icc (0:ℝ) 1) (hr : ∀ i j, 0 < r i j)
    (L : ℝ) (hL : 0 ≤ L) (hReg : ∀ i, CapLip (f i) L) :
    ∀ k, ∃ K, 0 ≤ K ∧ CapLip (capTest f z r k) K := by
  intro k
  rcases k with ⟨i,k⟩|⟨i,j,k⟩
  · refine Fin.cases ?_ (fun j => ?_) k
    · exact ⟨L,hL,hReg i⟩
    · exact ⟨L+1/2,by linarith,capLip_mul (hReg i) (capLip_shifted_coordinate j)
        (fun v => by rw [abs_of_nonneg (hf i v).1]; exact (hf i v).2) (fun v => by
          have h := abs_le.mp (Sphere.coord v j)
          exact abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩)⟩
  · exact ⟨(L+L+2/r i j)/(4*(Fintype.card I:ℝ)),div_nonneg (by linarith [div_nonneg (by norm_num : (0:ℝ) ≤ 2) (hr i j).le]) (by positivity),
      reservedBump_lip f z r hr hf L hL hReg i j k⟩

theorem capTest_lip (f : I → Vec → ℝ) (z : I → I → Fin 4 → Sphere) (r : I → I → ℝ)
    (hf : ∀ i (v : Sphere), f i v.val ∈ Set.Icc (0:ℝ) 1) (hr : ∀ i j, 0 < r i j)
    (L : ℝ) (hL : 0 ≤ L) (hReg : ∀ i, CapLip (f i) L) :
    ∃ K, 1 ≤ K ∧ ∀ i t v, dot t t = 1 → dot v v = 1 →
      (capTest f z r i t-capTest f z r i v)^2 ≤ K*distSq t v := by
  classical
  choose K hK hLip using capTest_lip_point f z r hf hr L hL hReg
  refine ⟨1+ ∑ i, (K i)^2, by linarith [Finset.sum_nonneg (s := (Finset.univ : Finset (CapTest I))) (fun j _ => sq_nonneg (K j))],?_⟩
  intro i t v ht hv
  apply ((hLip i).squared (hK i) ⟨t,ht⟩ ⟨v,hv⟩).trans
  have h := Finset.single_le_sum (fun (j : CapTest I) (_ : j ∈ Finset.univ) => sq_nonneg (K j))
    (Finset.mem_univ i)
  exact mul_le_mul_of_nonneg_right (by linarith) (Sphere.nonneg ⟨t,ht⟩ ⟨v,hv⟩)

variable {f : I → Vec → ℝ} {z : I → I → Fin 4 → Sphere} {r : I → I → ℝ}

theorem capTest_mass (T : PositiveTargets (capTest f z r))
    (hf : ∀ v, dot v v = 1 → ∑ i, f i v = 1) :
    ∑ i, T.μ (.inl (i,0)) = 1 := by
  classical
  let c : CapTest I → ℝ := Sum.elim (fun p => if p.2 = 0 then 1 else 0) (fun _ => 0)
  have h := T.linear c 1
  have he (g : CapTest I → ℝ) :
      ∑ l, c l*g l = ∑ i, g (.inl (i,0)) := by
    simp [c,Fintype.sum_sum_type,Fintype.sum_prod_type,ite_mul]
  rw [he] at h
  apply h
  intro v hv
  rw [he]
  exact hf v hv

def capTest_firstMoment (T : PositiveTargets (capTest f z r)) (i : I) (j : Fin 3) : ℝ :=
  (2*T.μ (.inl (i,j.succ))-T.μ (.inl (i,0)))/T.μ (.inl (i,0))

theorem capTest_moments (T : PositiveTargets (capTest f z r))
    (hf : ∀ v, dot v v = 1 → ∑ i, f i v = 1)
    (hm : ∀ i, 0 < T.μ (.inl (i,0))) (j : Fin 3) :
    ∑ i, T.μ (.inl (i,0)) * capTest_firstMoment T i j = 0 := by
  classical
  let c : CapTest I → ℝ :=
    Sum.elim (fun p => (if p.2 = j.succ then 2 else 0) - (if p.2 = 0 then 1 else 0)) (fun _ => 0)
  have he (g : CapTest I → ℝ) :
      ∑ l, c l*g l = ∑ i, (2*g (.inl (i,j.succ))-g (.inl (i,0))) := by
    simp [c,Fintype.sum_sum_type,Fintype.sum_prod_type,sub_mul,ite_mul,Finset.sum_sub_distrib]
  have h := T.ensemble_linear c 0
  rw [he] at h
  simp only [capTest_firstMoment,mul_div_cancel₀ _ (hm _).ne']
  apply h
  intro B _ N
  rw [he]
  have hc (i : I) :
      2*signedAverage N (capTest f z r (.inl (i,j.succ))) -
        signedAverage N (capTest f z r (.inl (i,0))) =
      ∑ b, (N.p b*f i (N.t b))*N.t b j := by
    simp only [signedAverage,Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun b _ => by
      change 2*(N.p b*(f i (N.t b)*((1+N.t b j)/2)))-N.p b*f i (N.t b) = _
      ring)
  simp only [hc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,← Finset.mul_sum,hf _ (N.unit _),mul_one,N.mean]

theorem capTest_lower (T : PositiveTargets (capTest f z r)) {P : I → Vec → Prop}
    (S : Tests P) (h : f = S.f) :
    Rotation.Lower S (fun i => T.μ (.inl (i,0))) := by
  intro κ hκ x U b hb
  let e : I ↪ CapTest I := ⟨fun i => .inl (i,0),by intro i j h; simpa using h⟩
  have he := T.lower κ hκ x (U.map e) b (fun v hv => by
    rw [Finset.sum_map]
    exact h ▸ hb v hv)
  rw [Finset.sum_map] at he
  exact he


end
end SingleCopyGisin.Svetlichny.PrivateFourParty
