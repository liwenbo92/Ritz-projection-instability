import RitzMain.Realization.LipschitzMollification
import RitzMain.Analysis.H01Closure
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Thickening

set_option autoImplicit false
noncomputable section

namespace RitzMain.Analysis.Sobolev

open MeasureTheory Filter Set Metric LipschitzMollification
open scoped NNReal ENNReal Convolution Distributions Pointwise RealInnerProductSpace Topology

variable {d : ℕ}

/-- The convolution stays in the closed thickening by the kernel radius. -/
theorem tsupport_compactMollification_subset {f : E d → ℝ}
    (φ : ContDiffBump (0 : E d)) {δ : ℝ} (hr : φ.rOut ≤ δ) :
    tsupport (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] φ.normed volume) ⊆
      cthickening δ (tsupport f) := by
  apply closure_minimal _ isClosed_cthickening
  intro x hx
  rcases support_convolution_subset (ContinuousLinearMap.mul ℝ ℝ) hx with
    ⟨u, hu, v, hv, rfl⟩
  have hv' : ‖v‖ < φ.rOut := by
    simpa only [φ.support_normed_eq, mem_ball, dist_zero_right] using hv
  apply mem_cthickening_of_dist_le (u + v) u δ (tsupport f) (subset_closure hu)
  simpa only [dist_eq_norm, add_sub_cancel_left] using hv'.le.trans hr

private def closureMollifier (d n : ℕ) : ContDiffBump (0 : E d) :=
  ⟨(1 / ((n : ℝ) + 1)) / 2, 1 / ((n : ℝ) + 1), by positivity,
    half_lt_self (by positivity)⟩

private theorem closureMollifier_radius_tendsto (d : ℕ) :
    Tendsto (fun n => (closureMollifier d n).rOut) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private theorem closureMollifier_radius_ratio (d n : ℕ) :
    (closureMollifier d n).rOut ≤ 2 * (closureMollifier d n).rIn := by
  simp only [closureMollifier]
  linarith

private theorem gradient_eq_zero_of_notMem_tsupport {f : E d → ℝ} {x : E d}
    (hx : x ∉ tsupport f) : gradient f x = 0 := by
  simp only [gradient, fderiv_of_notMem_tsupport ℝ hx, map_zero]

theorem exists_testFunction_global_H1_error_lt {f : E d → ℝ} {C : ℝ≥0}
    (hf : LipschitzWith C f) (hs : HasCompactSupport f)
    (Ω : TopologicalSpace.Opens (E d)) (hin : tsupport f ⊆ (Ω : Set (E d)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : TestFunction Ω ℝ ⊤,
      (∫ x : E d, ‖ψ x - f x‖ ^ 2) +
      (∫ x : E d, ‖gradient ψ x - gradient f x‖ ^ 2) < ε := by
  obtain ⟨a, ha, hinside⟩ := hs.isCompact.exists_cthickening_subset_open Ω.isOpen hin
  obtain ⟨b, hb, hcompact⟩ := hs.isCompact.exists_isCompact_cthickening
  let δ := min a b
  let K := cthickening δ (tsupport f)
  have hδ : 0 < δ := lt_min ha hb
  have hKcomp : IsCompact K :=
    hcompact.of_isClosed_subset isClosed_cthickening (cthickening_mono (min_le_right _ _) _)
  have hKsub : K ⊆ (Ω : Set (E d)) :=
    (cthickening_mono (min_le_left _ _) _).trans hinside
  have hfK : tsupport f ⊆ K := self_subset_cthickening _
  have herr := tendsto_integral_H1_error hf hs hKcomp.measure_lt_top
    (closureMollifier_radius_tendsto d) (Eventually.of_forall (closureMollifier_radius_ratio d))
  have hsupport : ∀ᶠ n : ℕ in atTop,
      tsupport (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (closureMollifier d n).normed volume)
        ⊆ K := by
    filter_upwards [(closureMollifier_radius_tendsto d).eventually (gt_mem_nhds hδ)] with n hn
    exact tsupport_compactMollification_subset (closureMollifier d n) hn.le
  obtain ⟨n, hnK, hn⟩ := (hsupport.and (herr.eventually (gt_mem_nhds hε))).exists
  let u := f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (closureMollifier d n).normed volume
  obtain ⟨hsmooth, hcs⟩ := compact_smooth_convolution hf hs
    ((closureMollifier d n).contDiff_normed (μ := volume) (n := (⊤ : ℕ∞)))
    ((closureMollifier d n).hasCompactSupport_normed (μ := volume))
  let ψ : TestFunction Ω ℝ ⊤ := ⟨u, hsmooth, hcs, hnK.trans hKsub⟩
  have hv :
      (∫ x in K, ‖u x - f x‖ ^ 2) = ∫ x : E d, ‖u x - f x‖ ^ 2 := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hu : u x = 0 := image_eq_zero_of_notMem_tsupport
      (show x ∉ tsupport u from fun h => hx (hnK h))
    have hf₀ : f x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hfK h))
    simp [hu, hf₀]
  have hg :
      (∫ x in K, ‖gradient u x - gradient f x‖ ^ 2) =
        ∫ x : E d, ‖gradient u x - gradient f x‖ ^ 2 := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [gradient_eq_zero_of_notMem_tsupport (fun h => hx (hnK h)),
      gradient_eq_zero_of_notMem_tsupport (fun h => hx (hfK h))]
    simp
  change (∫ x in K, ‖u x - f x‖ ^ 2) +
      (∫ x in K, ‖gradient u x - gradient f x‖ ^ 2) < ε at hn
  rw [hv, hg] at hn
  exact ⟨ψ, hn⟩

/-- Squared norm in the actual L² space is the integral of the squared
norm of a representative. -/
theorem norm_toLp_two_sq_eq_integral {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F]
    {f : E d → F} (hf : MemLp f 2 (volume : Measure (E d))) :
    ‖hf.toLp f‖ ^ 2 = ∫ x : E d, ‖f x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp hf] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

/-- The actual value-gradient L² pair of a compactly supported Lipschitz
function. -/
def compactLipschitzGraph {f : E d → ℝ} {C : ℝ≥0}
    (hf : LipschitzWith C f) (hs : HasCompactSupport f) : GraphL2 d :=
  ((hf.continuous.memLp_of_hasCompactSupport hs).toLp f,
    (WeakGradient.compact_lipschitz_memLp_gradient hf hs 2).toLp (gradient f))

theorem compactLipschitzGraph_mem_H01 {f : E d → ℝ} {C : ℝ≥0}
    (hf : LipschitzWith C f) (hs : HasCompactSupport f)
    (Ω : TopologicalSpace.Opens (E d)) (hin : tsupport f ⊆ (Ω : Set (E d))) :
    compactLipschitzGraph hf hs ∈ H01 Ω := by
  change compactLipschitzGraph hf hs ∈ closure (Set.range (testPairLinear Ω))
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨ψ, hψ⟩ := exists_testFunction_global_H1_error_lt hf hs Ω hin (sq_pos_of_pos hε)
  have hv :=
    norm_toLp_two_sq_eq_integral ((test_memLp_value Ω ψ).sub (hf.continuous.memLp_of_hasCompactSupport hs))
  have hg :=
    norm_toLp_two_sq_eq_integral ((test_memLp_gradient Ω ψ).sub
      (WeakGradient.compact_lipschitz_memLp_gradient hf hs 2))
  rw [MemLp.toLp_sub (test_memLp_value Ω ψ) (hf.continuous.memLp_of_hasCompactSupport hs)] at hv
  rw [MemLp.toLp_sub (test_memLp_gradient Ω ψ)
    (WeakGradient.compact_lipschitz_memLp_gradient hf hs 2)] at hg
  have hv' : ‖(testPairLinear Ω ψ).1 - (compactLipschitzGraph hf hs).1‖ ^ 2 =
      ∫ x : E d, ‖ψ x - f x‖ ^ 2 := hv
  have hg' : ‖(testPairLinear Ω ψ).2 - (compactLipschitzGraph hf hs).2‖ ^ 2 =
      ∫ x : E d, ‖gradient ψ x - gradient f x‖ ^ 2 := hg
  rw [← hv', ← hg'] at hψ
  refine ⟨testPairLinear Ω ψ, ⟨ψ, rfl⟩, ?_⟩
  rw [dist_comm, dist_eq_norm, Prod.norm_def]
  refine max_lt ?_ ?_
  · apply (sq_lt_sq₀ (norm_nonneg _) hε.le).mp
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans_lt hψ
  · apply (sq_lt_sq₀ (norm_nonneg _) hε.le).mp
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans_lt hψ

/-- The genuine H₀¹ element with this ambient L² value and Euclidean weak
gradient. The representation is an a.e. assertion in both coordinates. -/
theorem exists_H01_of_compactLipschitz {f : E d → ℝ} {C : ℝ≥0}
    (hf : LipschitzWith C f) (hs : HasCompactSupport f)
    (Ω : TopologicalSpace.Opens (E d)) (hin : tsupport f ⊆ (Ω : Set (E d))) :
    ∃ u : H01 Ω, (H01_value Ω u : E d → ℝ) =ᵐ[volume] f ∧
      (H01_gradient Ω u : E d → E d) =ᵐ[volume] gradient f := by
  let u : H01 Ω := ⟨compactLipschitzGraph hf hs, compactLipschitzGraph_mem_H01 hf hs Ω hin⟩
  exact ⟨u, MemLp.coeFn_toLp (hf.continuous.memLp_of_hasCompactSupport hs),
    MemLp.coeFn_toLp (WeakGradient.compact_lipschitz_memLp_gradient hf hs 2)⟩

end RitzMain.Analysis.Sobolev
