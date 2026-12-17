import RitzPk.Completion.Geometry.FaithfulLiftL2
import RitzPk.Completion.Geometry.CutPositivePart
import Mathlib.Analysis.Calculus.Rademacher

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.FaithfulLift
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter
open scoped NNReal ENNReal Distributions

variable {d : ℕ} {Ω D : TopologicalSpace.Opens (E d)}
  (e : E d ≃ₜ E d) {K : ℝ≥0}

theorem image_symm (he : e '' (Ω : Set (E d)) = (D : Set (E d))) :
    e.symm '' (D : Set (E d)) = (Ω : Set (E d)) := by
  rw [← he]
  ext x
  constructor
  · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    simpa only [e.symm_apply_apply] using hy
  · intro hx
    exact ⟨e x,⟨x,hx,rfl⟩,e.symm_apply_apply x⟩

/-- The inverse Lipschitz constant pays for the derivative. -/
theorem gradient_comp_ae (hg : LipschitzWith K e.symm) (φ : TestFunction Ω ℝ ⊤) :
    ∀ᵐ x ∂volume, ‖gradient ((φ : E d → ℝ) ∘ (e.symm : E d → E d)) x‖ ≤
      (K:ℝ) * ‖gradient φ (e.symm x)‖ := by
  filter_upwards [hg.ae_differentiableAt (μ := volume)] with x hx
  simp only [gradient,LinearIsometryEquiv.norm_map]
  rw [fderiv_comp x (φ.contDiff.differentiable (by simp) _) hx,mul_comm]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left (norm_fderiv_le_of_lipschitz ℝ hg (x₀ := x)) (norm_nonneg _))

/-- An actual graph element on D, without a regular-open premise. -/
theorem push_test (he : e '' (Ω : Set (E d)) = (D : Set (E d)))
    (hf : LipschitzWith K e) (hg : LipschitzWith K e.symm) (φ : TestFunction Ω ℝ ⊤) :
    ∃ v : H01 D, H01_value D v = pushL2 e hf (H01_value Ω (H01_test Ω φ)) ∧
      ‖H01_gradient D v‖ ≤ (K:ℝ) * ((factor d K).toReal * ‖H01_test Ω φ‖) := by
  obtain ⟨L,hφ⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    φ.hasCompactSupport φ.contDiff (by simp)
  have hs : tsupport ((φ : E d → ℝ) ∘ (e.symm : E d → E d)) ⊆ (D : Set (E d)) := by
    rw [← he]
    intro x hx
    have h := tsupport_comp_subset_preimage (φ : E d → ℝ) e.symm.continuous hx
    exact ⟨e.symm x,φ.tsupport_subset h,e.apply_symm_apply x⟩
  obtain ⟨v,hv,hg'⟩ := exists_H01_of_compactLipschitz (hφ.comp hg)
    (φ.hasCompactSupport.comp_homeomorph e.symm) D hs
  refine ⟨v,?_,?_⟩
  · apply Lp.ext
    exact hv.trans ((pushL2_ae e hf (H01_value Ω (H01_test Ω φ))).trans
      (ae_symm e hf (testPairLinear_value_ae Ω φ))).symm
  · let G := H01_gradient Ω (H01_test Ω φ)
    have hp : pushL2 e hf G =ᵐ[volume] fun x => gradient φ (e.symm x) :=
      (pushL2_ae e hf G).trans (ae_symm e hf (testPairLinear_gradient_ae Ω φ))
    calc
      _ ≤ ‖(K:ℝ) • pushL2 e hf G‖ := by
        apply Lp.norm_le_norm_of_ae_le
        filter_upwards [hg',hp,Lp.coeFn_smul (K:ℝ) (pushL2 e hf G),
          gradient_comp_ae e hg φ] with x hvx hpx hsm hgrad
        rw [hvx,hsm,Pi.smul_apply,hpx,norm_smul,Real.norm_of_nonneg K.coe_nonneg]
        exact hgrad
      _ = (K:ℝ) * ‖pushL2 e hf G‖ := by
        rw [norm_smul,Real.norm_of_nonneg K.coe_nonneg]
      _ ≤ _ := mul_le_mul_of_nonneg_left ((pushL2_bound e hf G).trans
        (mul_le_mul_of_nonneg_left (Cut.grad_le (H01_test Ω φ)) ENNReal.toReal_nonneg))
          K.coe_nonneg

/-- A factor of two avoids taking a second limit in the recovery bound. -/
def graphCost (d : ℕ) (K : ℝ≥0) : ℝ :=
  (factor d K).toReal + (K:ℝ) * ((factor d K).toReal * 2)

theorem push_exists (he : e '' (Ω : Set (E d)) = (D : Set (E d)))
    (hf : LipschitzWith K e) (hg : LipschitzWith K e.symm) (u : H01 Ω) :
    ∃ v : H01 D, H01_value D v =ᵐ[volume] (H01_value Ω u) ∘ (e.symm : E d → E d) ∧
      ‖v‖ ≤ graphCost d K * ‖u‖ := by
  by_cases hz : u = 0
  · subst u
    refine ⟨0,?_,by simp⟩
    rw [map_zero,map_zero]
    have h0 : (0 : FunctionL2 d) =ᵐ[volume] (fun _ => (0:ℝ)) := Lp.coeFn_zero ℝ 2 volume
    filter_upwards [h0,ae_symm e hf h0] with x hu hv
    exact hu.trans hv.symm
  let a := (factor d K).toReal
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  let G := (K:ℝ) * (a * (2 * ‖u‖))
  have hG : 0 ≤ G := by unfold G; positivity
  obtain ⟨v,hv,hvg⟩ := Cut.recover D (pushL2 e hf (H01_value Ω u)) hG (by
    intro δ hδ
    have hpos : 0 < a + 1 := by positivity
    obtain ⟨φ,hφ⟩ := Cut.test_close u (lt_min (div_pos hδ hpos) (norm_pos_iff.mpr hz))
    obtain ⟨hδ',hu'⟩ := lt_min_iff.mp hφ
    obtain ⟨w,hw,hwg⟩ := push_test e he hf hg φ
    refine ⟨w,?_,hwg.trans ?_⟩
    · rw [hw,← pushL2_sub,← map_sub]
      apply (pushL2_bound e hf _).trans
      calc
        _ ≤ (a + 1) * ‖H01_test Ω φ - u‖ :=
          mul_le_mul (le_add_of_nonneg_right zero_le_one) (Cut.value_le _)
            (norm_nonneg _) hpos.le
        _ ≤ δ := by rw [mul_comm]; exact ((lt_div_iff₀ hpos).mp hδ').le
    · have hn : ‖H01_test Ω φ‖ ≤ 2 * ‖u‖ := by
        linarith [norm_sub_norm_le (H01_test Ω φ) u]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn ha) K.coe_nonneg)
  refine ⟨v,by rw [hv]; exact pushL2_ae e hf _,?_⟩
  have heq : graphCost d K * ‖u‖ = a * ‖u‖ + G := by
    unfold graphCost G a
    ring
  rw [Cut.norm_graph,heq,hv]
  exact max_le ((pushL2_bound e hf _).trans
    ((mul_le_mul_of_nonneg_left (Cut.value_le u) ha).trans (le_add_of_nonneg_right hG)))
      (hvg.trans (le_add_of_nonneg_left (mul_nonneg ha (norm_nonneg _))))

section
variable (he : e '' (Ω : Set (E d)) = (D : Set (E d)))
  (hf : LipschitzWith K e) (hg : LipschitzWith K e.symm)

def push (u : H01 Ω) : H01 D := (push_exists e he hf hg u).choose

theorem push_ae (u : H01 Ω) :
    H01_value D (push e he hf hg u) =ᵐ[volume] (H01_value Ω u) ∘ (e.symm : E d → E d) :=
  (push_exists e he hf hg u).choose_spec.1

def pushLinear : H01 Ω →ₗ[ℝ] H01 D where
  toFun := push e he hf hg
  map_add' u v := by
    apply H01_value_injective D
    rw [map_add]
    apply Lp.ext
    refine (push_ae e he hf hg (u+v)).trans ?_
    rw [map_add]
    filter_upwards [ae_symm e hf (Lp.coeFn_add (H01_value Ω u) (H01_value Ω v)),
      Lp.coeFn_add (H01_value D (push e he hf hg u)) (H01_value D (push e he hf hg v)),
      push_ae e he hf hg u,push_ae e he hf hg v] with x hs ht hu hv
    simp only [Function.comp_apply,Pi.add_apply] at hu hv ⊢
    rw [hs,ht,Pi.add_apply,Pi.add_apply,hu,hv]
  map_smul' r u := by
    apply H01_value_injective D
    simp only [RingHom.id_apply,map_smul]
    apply Lp.ext
    refine (push_ae e he hf hg (r • u)).trans ?_
    rw [map_smul]
    filter_upwards [ae_symm e hf (Lp.coeFn_smul r (H01_value Ω u)),
      Lp.coeFn_smul r (H01_value D (push e he hf hg u)),
      push_ae e he hf hg u] with x hs ht hu
    simp only [Function.comp_apply] at hu ⊢
    rw [hs,ht,Pi.smul_apply,Pi.smul_apply,hu]

def pushCLM : H01 Ω →L[ℝ] H01 D :=
  (pushLinear e he hf hg).mkContinuous (graphCost d K)
    (fun u => (push_exists e he hf hg u).choose_spec.2)

theorem push_inverse (hi : e.symm '' (D : Set (E d)) = (Ω : Set (E d))) (u : H01 Ω) :
    pushCLM e.symm hi hg hf (pushCLM e he hf hg u) = u := by
  apply H01_value_injective Ω
  apply Lp.ext
  refine (push_ae e.symm hi hg hf (push e he hf hg u)).trans ?_
  filter_upwards [ae_symm e.symm hg (push_ae e he hf hg u)] with x hx
  change H01_value D (push e he hf hg u) (e x) = H01_value Ω u x
  change H01_value D (push e he hf hg u) (e x) = H01_value Ω u (e.symm (e x)) at hx
  rwa [e.symm_apply_apply] at hx

/-- The inverse is the actual opposite composition on the ambient support. -/
def equiv : H01 Ω ≃L[ℝ] H01 D :=
  ContinuousLinearEquiv.equivOfInverse (pushCLM e he hf hg)
    (pushCLM e.symm (image_symm e he) hg hf)
    (push_inverse e he hf hg (image_symm e he))
    (push_inverse e.symm (image_symm e he) hg hf he)

theorem equiv_value (u : H01 Ω) :
    H01_value D (equiv e he hf hg u) =ᵐ[volume] (H01_value Ω u) ∘ (e.symm : E d → E d) :=
  push_ae e he hf hg u

theorem equiv_inverse_value (v : H01 D) :
    H01_value Ω ((equiv e he hf hg).symm v) =ᵐ[volume] (H01_value D v) ∘ (e : E d → E d) :=
  push_ae e.symm (image_symm e he) hg hf v

end
end RitzPk.Completion.Geometry.FaithfulLift
