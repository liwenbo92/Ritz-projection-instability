import RitzMain.Realization.LipschitzMollification
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Thickening

/-!
Convolution of the genuine ambient L² graph, followed by local
Lipschitz regularity on a convex open set. The gradient bound is only
assumed on that open set. Compactness of each segment supplies a
radius for which all averaging kernels stay in the set.

The weak convolution argument adapts the immutable planar Ritz71 Core
WeakConvolution and WeakLipschitzRepresentative, using the existing
all-dimensional HasWeakGradientL2 definition. No planar object is
imported.
-/

set_option autoImplicit false
noncomputable section

namespace RitzMain.Analysis.Sobolev.WeakPairMollification

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Convolution Distributions Pointwise RealInnerProductSpace Topology

variable {d : ℕ}

private theorem integral_fderiv_kernel (q : GraphL2 d) (hq : HasWeakGradientL2 q)
    {ψ : E d → ℝ} (hψ : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ) (hsψ : HasCompactSupport ψ)
    (x v : E d) :
    (∫ t : E d, q.1 t * fderiv ℝ ψ (x - t) v) =
      ∫ t : E d, inner ℝ (q.2 t) v * ψ (x - t) := by
  let φ : TestFunction (⊤ : TopologicalSpace.Opens (E d)) ℝ ⊤ :=
    ⟨(fun t => ψ (x - t)), hψ.comp (contDiff_const.sub contDiff_id),
      hsψ.comp_homeomorph (Homeomorph.subLeft x), Set.subset_univ _⟩
  have hd (t : E d) : fderiv ℝ φ t v = -(fderiv ℝ ψ (x - t) v) := by
    have he : (φ : E d → ℝ) = ψ ∘ (fun t => x - t) := rfl
    have hdsub : DifferentiableAt ℝ (fun z : E d => x - z) t :=
      ((differentiable_const x).sub differentiable_id).differentiableAt
    rw [he, fderiv_comp t (hψ.differentiable (by simp)).differentiableAt hdsub]
    have hs : HasFDerivAt (fun z : E d => x - z) (-ContinuousLinearMap.id ℝ (E d)) t := by
      simpa using! (hasFDerivAt_const x t).sub (hasFDerivAt_id t)
    rw [hs.fderiv]
    simp
  have h := (hasWeakGradientL2_iff_integral q).mp hq φ v
  simp_rw [hd, mul_neg, integral_neg] at h
  exact neg_injective h

theorem fderiv_convolution_eq (q : GraphL2 d) (hq : HasWeakGradientL2 q)
    {ψ : E d → ℝ} (hψ : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ) (hsψ : HasCompactSupport ψ)
    (x v : E d) :
    fderiv ℝ ((q.1 : E d → ℝ) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] ψ) x v =
      ∫ t : E d, inner ℝ (q.2 t) v * ψ (x - t) := by
  have h1 : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
  have hf := functionL2_locallyIntegrable q.1
  have hd := hsψ.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hf h1 x
  rw [hd.fderiv]
  change (∫ t : E d, ((ContinuousLinearMap.mul ℝ ℝ).precompR (E d))
    (q.1 t) (fderiv ℝ ψ (x - t))) v = _
  rw [ContinuousLinearMap.integral_apply]
  · exact integral_fderiv_kernel q hq hψ hsψ x v
  · exact (hsψ.fderiv ℝ).convolutionExists_right
      ((ContinuousLinearMap.mul ℝ ℝ).precompR (E d)) hf (h1.continuous_fderiv one_ne_zero) x

theorem gradient_convolution_eq (q : GraphL2 d) (hq : HasWeakGradientL2 q)
    {ψ : E d → ℝ} (hψ : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ)
    (hsψ : HasCompactSupport ψ) (x : E d) :
    gradient ((q.1 : E d → ℝ) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] ψ) x =
      (ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (q.2 : E d → E d)) x := by
  have hint := (hsψ.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
    hψ.continuous (gradientL2_locallyIntegrable q.2) x).integrable_swap
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left, fderiv_convolution_eq q hq hψ hsψ, convolution_lsmul_swap]
  calc
    (∫ t : E d, inner ℝ (q.2 t) v * ψ (x - t)) =
        ∫ t : E d, inner ℝ v (ψ (x - t) • q.2 t) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun t => by
        dsimp only
        rw [real_inner_smul_right, real_inner_comm (q.2 t) v, mul_comm])
    _ = inner ℝ v (∫ t : E d, ψ (x - t) • q.2 t) := integral_inner hint v
    _ = inner ℝ (∫ t : E d, ψ (x - t) • q.2 t) v := real_inner_comm _ _

theorem norm_bump_convolution_le_on_ball {G : E d → E d} {U : Set (E d)}
    {C : ℝ≥0} (hG : ∀ᵐ y : E d, y ∈ U → ‖G y‖ ≤ C)
    (φ : ContDiffBump (0 : E d)) (x : E d) (hball : ball x φ.rOut ⊆ U) :
    ‖(φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] G) x‖ ≤ C := by
  rw [convolution_lsmul_swap]
  have hi : Integrable (fun y : E d => φ.normed volume (x - y) * (C : ℝ)) volume := by
    apply Integrable.mul_const
    exact (integrable_comp_sub_left (φ.normed volume) x).mpr φ.integrable_normed
  calc
    _ ≤ ∫ y : E d, φ.normed volume (x - y) * (C : ℝ) := by
      apply norm_integral_le_of_norm_le hi
      filter_upwards [hG] with y hy
      by_cases hxy : y ∈ ball x φ.rOut
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (φ.nonneg_normed _)]
        exact mul_le_mul_of_nonneg_left (hy (hball hxy)) (φ.nonneg_normed _)
      · have hz : φ.normed volume (x - y) = 0 := by
          by_contra he
          have hs : x - y ∈ Function.support (φ.normed volume) := he
          rw [φ.support_normed_eq, mem_ball, dist_zero_right] at hs
          exact hxy (by simpa only [mem_ball, dist_comm y x, dist_eq_norm] using hs)
        simp [hz]
    _ = C := by rw [integral_mul_const, integral_sub_left_eq_self, φ.integral_normed, one_mul]

theorem nnnorm_fderiv_bump_convolution_le_on_ball (q : GraphL2 d) (hq : HasWeakGradientL2 q)
    {U : Set (E d)} {C : ℝ≥0} (hG : ∀ᵐ y : E d, y ∈ U → ‖q.2 y‖ ≤ C)
    (φ : ContDiffBump (0 : E d)) (x : E d) (hball : ball x φ.rOut ⊆ U) :
    ‖fderiv ℝ ((q.1 : E d → ℝ) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] φ.normed volume) x‖₊ ≤ C := by
  apply NNReal.coe_le_coe.mp
  change ‖fderiv ℝ _ x‖ ≤ (C : ℝ)
  have he : ‖gradient ((q.1 : E d → ℝ) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] φ.normed volume) x‖ =
      ‖fderiv ℝ ((q.1 : E d → ℝ) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] φ.normed volume) x‖ := by
    simp only [gradient, LinearIsometryEquiv.norm_map]
  rw [← he, gradient_convolution_eq q hq φ.contDiff_normed φ.hasCompactSupport_normed]
  exact norm_bump_convolution_le_on_ball hG φ x hball

private def repMollifier (d n : ℕ) : ContDiffBump (0 : E d) :=
  ⟨(1 / ((n : ℝ) + 1)) / 2, 1 / ((n : ℝ) + 1), by positivity,
    half_lt_self (by positivity)⟩

private theorem repMollifier_radius_tendsto (d : ℕ) :
    Tendsto (fun n => (repMollifier d n).rOut) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private theorem repMollifier_radius_ratio (d n : ℕ) :
    (repMollifier d n).rOut ≤ 2 * (repMollifier d n).rIn := by
  simp only [repMollifier]
  linarith

/-- A genuine weak gradient with an essential bound on a convex open
set gives a Lipschitz representative on that set. The real-valued
extension only serves to define its continuous boundary values. -/
theorem exists_lipschitzRepresentative_on_convexOpen
    (q : GraphL2 d) (hq : HasWeakGradientL2 q)
    (U : Set (E d)) (hU : IsOpen U) (hconv : Convex ℝ U) {C : ℝ≥0}
    (hG : ∀ᵐ y : E d ∂volume.restrict U, ‖q.2 y‖ ≤ C) :
    ∃ g : E d → ℝ, LipschitzWith C g ∧ (q.1 : E d → ℝ) =ᵐ[volume.restrict U] g := by
  let F (n : ℕ) := (q.1 : E d → ℝ) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
    (repMollifier d n).normed volume
  have hDiff (n : ℕ) : Differentiable ℝ (F n) :=
    ((repMollifier d n).hasCompactSupport_normed.contDiff_convolution_right _
      (functionL2_locallyIntegrable q.1)
      ((repMollifier d n).contDiff_normed (n := (⊤ : ℕ∞)))).differentiable (by simp)
  have hG' := (ae_restrict_iff' hU.measurableSet).mp hG
  have hlim : ∀ᵐ x : E d, Tendsto (fun n => F n x) atTop (𝓝 (q.1 x)) := by
    simpa only [F, LipschitzMollification.scalar_convolution_flip] using
      ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
        (repMollifier_radius_tendsto d) (Eventually.of_forall (repMollifier_radius_ratio d))
        (functionL2_locallyIntegrable q.1)
  let V := {x ∈ U | Tendsto (fun n => F n x) atTop (𝓝 (q.1 x))}
  have hLip : LipschitzOnWith C (q.1 : E d → ℝ) V := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    let S := segment ℝ x y
    have hS : S ⊆ U := hconv.segment_subset hx.1 hy.1
    have hScompact : IsCompact S := by
      change IsCompact (segment ℝ x y)
      rw [segment_eq_image]
      exact isCompact_Icc.image
        (((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const))
    obtain ⟨δ, hδ, hSδ⟩ := hScompact.exists_cthickening_subset_open hU hS
    apply le_of_tendsto (hx.2.dist hy.2)
    filter_upwards [(repMollifier_radius_tendsto d).eventually (gt_mem_nhds hδ)] with n hn
    have hbound (z : E d) (hz : z ∈ S) : ‖fderiv ℝ (F n) z‖₊ ≤ C := by
      apply nnnorm_fderiv_bump_convolution_le_on_ball q hq hG' (repMollifier d n) z
      intro w hw
      exact hSδ (mem_cthickening_of_dist_le w z δ S hz ((mem_ball.mp hw).trans hn).le)
    have hFn := (convex_segment (𝕜 := ℝ) x y).lipschitzOnWith_of_nnnorm_fderiv_le
      (fun z _ => hDiff n z) hbound
    exact hFn.dist_le_mul x (left_mem_segment ℝ x y) y (right_mem_segment ℝ x y)
  obtain ⟨g, hg, he⟩ := hLip.extend_real
  refine ⟨g, hg, (ae_restrict_iff' hU.measurableSet).mpr ?_⟩
  filter_upwards [hlim] with x hx hxU
  exact he ⟨hxU, hx⟩

end RitzMain.Analysis.Sobolev.WeakPairMollification
