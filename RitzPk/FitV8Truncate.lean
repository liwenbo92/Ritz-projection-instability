import RitzPk.FitV8Boundary
noncomputable section
set_option autoImplicit false
namespace RitzPk.FitV8
open RitzMain.Analysis.Sobolev RitzMain.Geometry Completion Completion.Public Set Metric Filter
open scoped NNReal Topology Classical
variable {d : ℕ}
theorem truncate (hd : 0 < d) {K : ℝ} (hK : 0 < K) :
    ∃ a M : ℝ, 0 < a ∧ 0 < M ∧ ∀ (r c : ℝ), 0 ≤ r → r ≤ a → 0 ≤ c →
      ∀ (U : Set (E d)) (F : E d → E d),
        (∀ x ∈ U, dist (F x) x ≤ K*c) →
        (∀ x ∈ U, ∀ y ∈ U, dist (F x-x) (F y-y) ≤ K*r*dist x y) →
        ∀ (b t : ℝ), U ⊆ closedBall 0 b → 0 < t → c ≤ r*t →
        ∃ W : E d ≃ₜ E d, EqOn W id (ball 0 (b+t))ᶜ ∧ EqOn W F U ∧
          LipschitzWith 2 W ∧ LipschitzWith 2 W.symm ∧
          (∀ x, dist (W x) x ≤ M*c) ∧
          (∀ x y, dist (W x-x) (W y-y) ≤ M*r*dist x y) := by
  letI : NeZero d := ⟨hd.ne'⟩
  obtain ⟨B,hB,hext⟩ := exists_bounded_lipschitz_extension_constant (E := E d)
  let M := (B : ℝ)*K
  have hM : 0 < M := mul_pos (show 0 < (B : ℝ) from hB) hK
  refine ⟨(1/2)/M,M,div_pos (by norm_num) hM,hM,?_⟩
  intro r c hr ha hc U F hmove hres R t hR ht hct
  obtain ⟨Z,hs,hout,hv,hl⟩ := Completion.Public.FixedFlowHeight.extend_outside hR ht (mul_nonneg hK.le hc)
    (mul_nonneg hK.le hr) (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hct hK.le) F hmove hres
  let S := U ∪ (ball 0 (R+t))ᶜ
  let g : E d → E d := fun x => Z x-x
  let b : ℝ≥0 := ⟨K*r,mul_nonneg hK.le hr⟩
  let m : ℝ≥0 := ⟨K*c,mul_nonneg hK.le hc⟩
  have hlip : LipschitzOnWith b g S := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    exact hl x hx y hy
  have hnorm : ∀ x ∈ S, ‖g x‖ ≤ (m : ℝ) := by
    intro x hx
    simpa only [dist_eq_norm] using! hv x hx
  obtain ⟨e,heq,he,hebound⟩ := hext S g b m hlip hnorm
  have hhalf : LipschitzWith (1/2 : ℝ≥0) e := by
    apply he.weaken
    change ((B*b : ℝ≥0) : ℝ) ≤ ((1/2 : ℝ≥0) : ℝ)
    rw [NNReal.coe_mul,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
    change (B : ℝ)*(K*r) ≤ 1/2
    rw [← mul_assoc,mul_comm _ r]
    exact (le_div_iff₀ hM).mp ha
  obtain ⟨W,hW,hforward,hback⟩ :=
    RitzMain.Geometry.Collar.exists_halfLipschitz_ambientHomeomorph hhalf
  have hagree (x : E d) (hx : x ∈ U) : W x = F x := by
    rw [hW,heq (Or.inl hx)]
    dsimp only [g]
    rw [hs hx]
    abel
  refine ⟨W,?_,fun _ hx => hagree _ hx,hforward.weaken ?_,hback,?_,?_⟩
  · intro x hx
    rw [hW,heq (Or.inr hx)]
    simp only [g,hout hx,id_eq,sub_self,add_zero]
  · rw [← NNReal.coe_le_coe,NNReal.coe_add,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
    norm_num
  · intro x
    rw [dist_eq_norm,hW,add_sub_cancel_left]
    apply (hebound x).trans_eq
    rw [NNReal.coe_mul]
    exact (mul_assoc (B : ℝ) K c).symm
  · intro x y
    rw [hW,hW,add_sub_cancel_left,add_sub_cancel_left]
    apply (he.dist_le_mul x y).trans_eq
    rw [NNReal.coe_mul]
    exact congrArg (· * dist x y) (mul_assoc (B : ℝ) K r).symm

end RitzPk.FitV8
