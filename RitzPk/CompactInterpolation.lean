import RitzPk.CompactInterpolationError

noncomputable section
set_option autoImplicit false

namespace RitzPk
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open Set Metric Filter Completion MeasureTheory
open scoped Classical Topology Distributions NNReal ENNReal

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

namespace CompactInterpolation

/-- A compact Lipschitz representative controls the actual ambient
weak gradient by the L2 norm of a single compact-set indicator. -/
theorem gradient_norm_le {w : H01 Ω} {g : E d → ℝ} {L : ℝ≥0}
    (hL : LipschitzWith L g) {K : Set (E d)} (hK : IsCompact K) (hs : tsupport g ⊆ K)
    (hw : (H01_gradient Ω w : E d → E d) =ᵐ[volume] gradient g) :
    ‖H01_gradient Ω w‖ ≤ (L : ℝ) * ‖compactIndicatorL2 K hK‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hw,compactIndicatorL2_ae K hK] with x hx hi
  rw [hx,hi]
  by_cases hxK : x ∈ K
  · simp only [indicator_of_mem hxK,norm_one,mul_one]
    simpa only [gradient,LinearIsometryEquiv.norm_map] using
      norm_fderiv_le_of_lipschitz ℝ hL (x₀ := x)
  · have hnot : x ∉ tsupport g := fun h => hxK (hs h)
    simp only [indicator_of_notMem hxK,gradient,
      fderiv_of_notMem_tsupport ℝ hnot,map_zero,norm_zero,mul_zero,le_refl]

theorem essential_le {w : H01 Ω} {g : E d → ℝ} {A : ℝ}
    (hw : (H01_value Ω w : E d → ℝ) =ᵐ[volume] g) (hA : ∀ x, ‖g x‖ ≤ A) :
    physicalEssentialSup Ω w ≤ ENNReal.ofReal A := by
  rw [physicalEssentialSup,eLpNorm_exponent_top]
  apply eLpNormEssSup_le_of_ae_bound
  filter_upwards [hw.filter_mono (ae_mono Measure.restrict_le_self)] with x hx
  rw [hx]
  exact hA x

/-- The norm estimates and a.e. values belong to the same witness.
Construct the error in H01 first, then subtract it from the test pair. -/
theorem one_mesh {M : MappedMesh Ω} {k : ℕ} {K : Set (E d)} {κ C : ℝ}
    (u : TestFunction Ω ℝ ⊤) (hk : 1 ≤ k) (hl : LocalAffine M K κ)
    (hs : Protected M (u : E d → ℝ) K) (huK : tsupport (u : E d → ℝ) ⊆ K)
    (hK : IsCompact K) (hKΩ : K ⊆ (Ω : Set (E d))) (hC : 0 ≤ C)
    (he : CellEstimate k (u : E d → ℝ) κ C) :
    ∃ v : H01 Ω, v ∈ (M.pkStage k).V ∧
      (H01_value Ω v : E d → ℝ) =ᵐ[volume] interpolant M k u ∧
      ‖H01_gradient Ω (H01_test Ω u - v)‖ ≤ (C * ‖compactIndicatorL2 K hK‖) * M.maxDiameter ^ k ∧
      physicalEssentialSup Ω (H01_test Ω u - v) ≤ ENNReal.ofReal (C * M.maxDiameter ^ (k+1)) := by
  let g := (u : E d → ℝ) - interpolant M k u
  have hg : tsupport g ⊆ K := error_tsupport_subset hk hs huK hK.isClosed
  have hgc : HasCompactSupport g := hK.of_isClosed_subset isClosed_closure hg
  have hL := error_lipschitz hk (u.contDiff.differentiable (by simp)) hl hs huK hKΩ hC he
  obtain ⟨w,hw,hdw⟩ := exists_H01_of_compactLipschitz hL hgc Ω (hg.trans hKΩ)
  have hv : (H01_value Ω (H01_test Ω u - w) : E d → ℝ) =ᵐ[volume] interpolant M k u := by
    rw [map_sub]
    have hu : (H01_value Ω (H01_test Ω u) : E d → ℝ) =ᵐ[volume] (u : E d → ℝ) :=
      testPairLinear_value_ae Ω u
    filter_upwards [Lp.coeFn_sub (H01_value Ω (H01_test Ω u)) (H01_value Ω w),hu,hw]
      with x hsub hux hwx
    rw [hsub,Pi.sub_apply,hux,hwx,Pi.sub_apply,sub_sub_cancel]
  refine ⟨H01_test Ω u - w,mapped_membership hk hl hs hv,hv,?_⟩
  rw [sub_sub_cancel]
  constructor
  · have hgrad := gradient_norm_le hL hK hg hdw
    exact hgrad.trans (by change C * M.maxDiameter ^ k * _ ≤ _; rw [mul_right_comm])
  · exact essential_le hw (error_uniform hk hl hs huK hKΩ hC he)

end CompactInterpolation

open CompactInterpolation

/-- The strong form with the actual interpolant, an ENNReal upper bound
and a uniform positive constant fixed before the stage index. -/
theorem compactInterpolation_certificate (k : ℕ) (hk : 1 ≤ k)
    (u : TestFunction Ω ℝ ⊤) (M : ℕ → MappedMesh Ω)
    (hH : Tendsto (fun j => (M j).maxDiameter) atTop (𝓝 0))
    (K : Set (E d)) (hK : IsCompact K) (hKΩ : K ⊆ (Ω : Set (E d)))
    (hs : tsupport (u : E d → ℝ) ⊆ interior K) (κ : ℝ) (hκ : 0 < κ)
    (hlocal : ∀ᶠ j in atTop, LocalAffine (M j) K κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop, ∃ v : H01 Ω, v ∈ ((M j).pkStage k).V ∧
      (H01_value Ω v : E d → ℝ) =ᵐ[volume] interpolant (M j) k u ∧
      ‖H01_gradient Ω (H01_test Ω u - v)‖ ≤ C * (M j).maxDiameter ^ k ∧
      physicalEssentialSup Ω (H01_test Ω u - v) ≤ ENNReal.ofReal (C * (M j).maxDiameter ^ (k+1)) := by
  obtain ⟨A,hA,he⟩ := test_cell_estimate u hk hκ
  let B := A * ‖compactIndicatorL2 K hK‖
  refine ⟨max A B,lt_max_of_lt_left hA,?_⟩
  filter_upwards [hlocal,eventually_protected u u.hasCompactSupport K hs M hH] with j hl hpr
  obtain ⟨v,hv,hi,hg,hu⟩ := one_mesh u hk hl hpr (hs.trans interior_subset) hK hKΩ hA.le he
  refine ⟨v,hv,hi,hg.trans ?_,hu.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · exact mul_le_mul_of_nonneg_right (le_max_right A B) (pow_nonneg (max_nonneg _) _)
  · exact mul_le_mul_of_nonneg_right (le_max_left A B) (pow_nonneg (max_nonneg _) _)

/-- High-order compact-test approximation on the same mapped meshes
in every dimension used in the Ritz estimates. -/
theorem compactInterpolation (_hd : 2 ≤ d) (k : ℕ) (hk : 1 ≤ k)
    (u : TestFunction Ω ℝ ⊤) (M : ℕ → MappedMesh Ω)
    (hH : Tendsto (fun j => (M j).maxDiameter) atTop (𝓝 0))
    (K : Set (E d)) (hK : IsCompact K) (hKΩ : K ⊆ (Ω : Set (E d)))
    (hs : tsupport (u : E d → ℝ) ⊆ interior K) (κ : ℝ) (hκ : 0 < κ)
    (hlocal : ∀ᶠ j in atTop, LocalAffine (M j) K κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop, ∃ v : H01 Ω, v ∈ ((M j).pkStage k).V ∧
      ‖H01_gradient Ω (H01_test Ω u - v)‖ ≤ C * (M j).maxDiameter ^ k ∧
      (physicalEssentialSup Ω (H01_test Ω u - v)).toReal ≤ C * (M j).maxDiameter ^ (k+1) := by
  obtain ⟨C,hC,h⟩ := compactInterpolation_certificate k hk u M hH K hK hKΩ hs κ hκ hlocal
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with j hj
  obtain ⟨v,hv,_,hg,hu⟩ := hj
  refine ⟨v,hv,hg,(ENNReal.toReal_mono ENNReal.ofReal_ne_top hu).trans ?_⟩
  exact (ENNReal.toReal_ofReal (mul_nonneg hC.le (pow_nonneg (max_nonneg _) _))).le

end RitzPk
