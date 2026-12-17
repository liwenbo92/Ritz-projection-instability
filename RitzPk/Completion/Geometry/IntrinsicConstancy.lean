import RitzMain.Realization.WeakPairMollification

/-!
# Local constancy from a distributional identity

The signed density is only locally integrable. Reflect a smooth kernel
inside the open set before applying the test identity. The corresponding
convolution has zero derivative on every segment whose closed thickening
stays inside. Use the P1 mollification argument on pairs of convergence
points, so the conclusion holds on the full open set.

-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Intrinsic
open RitzMain.Analysis.Sobolev MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Convolution Distributions Pointwise Topology

variable {d : ℕ}

private theorem kernel_derivative_zero (U : TopologicalSpace.Opens (E d))
    (u : E d → ℝ)
    (hweak : ∀ φ : TestFunction U ℝ ⊤, ∀ a : E d,
      (∫ x, u x * fderiv ℝ (φ : E d → ℝ) x a) = 0)
    {ψ : E d → ℝ} (hψ : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ) (hsψ : HasCompactSupport ψ)
    (x : E d) (hsub : tsupport (fun t => ψ (x - t)) ⊆ (U : Set (E d))) (v : E d) :
    (∫ t : E d, u t * fderiv ℝ ψ (x - t) v) = 0 := by
  let φ : TestFunction U ℝ ⊤ :=
    ⟨(fun t => ψ (x - t)), hψ.comp (contDiff_const.sub contDiff_id),
      hsψ.comp_homeomorph (Homeomorph.subLeft x), hsub⟩
  have hd (t : E d) : fderiv ℝ φ t v = -(fderiv ℝ ψ (x - t) v) := by
    have he : (φ : E d → ℝ) = ψ ∘ (fun t => x - t) := rfl
    have hdsub : DifferentiableAt ℝ (fun z : E d => x - z) t :=
      ((differentiable_const x).sub differentiable_id).differentiableAt
    rw [he, fderiv_comp t (hψ.differentiable (by simp)).differentiableAt hdsub]
    have hs : HasFDerivAt (fun z : E d => x - z) (-ContinuousLinearMap.id ℝ (E d)) t := by
      simpa using! (hasFDerivAt_const x t).sub (hasFDerivAt_id t)
    rw [hs.fderiv]
    simp
  have h := hweak φ v
  simp_rw [hd, mul_neg, integral_neg] at h
  exact neg_eq_zero.mp h

private theorem mollified_derivative_zero (U : TopologicalSpace.Opens (E d))
    (u : E d → ℝ) (hu : LocallyIntegrable u volume)
    (hweak : ∀ φ : TestFunction U ℝ ⊤, ∀ a : E d,
      (∫ x, u x * fderiv ℝ (φ : E d → ℝ) x a) = 0)
    (φ : ContDiffBump (0 : E d)) (x : E d)
    (hball : closedBall x φ.rOut ⊆ (U : Set (E d))) :
    fderiv ℝ (u ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] φ.normed volume) x = 0 := by
  have hsub : tsupport (fun t => φ.normed volume (x - t)) ⊆ (U : Set (E d)) := by
    apply Subset.trans _ hball
    apply closure_minimal _ isClosed_closedBall
    intro t ht
    have hm : x - t ∈ Function.support (φ.normed volume) := ht
    rw [φ.support_normed_eq, mem_ball, dist_zero_right] at hm
    rw [mem_closedBall, dist_comm, dist_eq_norm]
    exact hm.le
  have hψ : ContDiff ℝ (↑(⊤ : ℕ∞)) (φ.normed volume) := φ.contDiff_normed
  have hsψ : HasCompactSupport (φ.normed volume) := φ.hasCompactSupport_normed
  have h1 : ContDiff ℝ 1 (φ.normed volume) := hψ.of_le (by simp)
  have hd := hsψ.hasFDerivAt_convolution_right
    (ContinuousLinearMap.mul ℝ ℝ) hu h1 x
  apply ContinuousLinearMap.ext
  intro v
  rw [hd.fderiv]
  change (∫ t : E d, ((ContinuousLinearMap.mul ℝ ℝ).precompR (E d))
    (u t) (fderiv ℝ (φ.normed volume) (x - t))) v = 0
  rw [ContinuousLinearMap.integral_apply]
  · exact kernel_derivative_zero U u hweak hψ hsψ x hsub v
  · exact (hsψ.fderiv ℝ).convolutionExists_right
      ((ContinuousLinearMap.mul ℝ ℝ).precompR (E d)) hu (h1.continuous_fderiv one_ne_zero) x

private def densityMollifier (d n : ℕ) : ContDiffBump (0 : E d) :=
  ⟨(1 / ((n : ℝ) + 1)) / 2, 1 / ((n : ℝ) + 1), by positivity,
    half_lt_self (by positivity)⟩

/-- The density agrees almost everywhere with a single constant on a convex open set. No boundary test is used. -/
theorem ae_constant_of_convex_tests (U : TopologicalSpace.Opens (E d))
    (hconv : Convex ℝ (U : Set (E d))) (u : E d → ℝ) (hu : LocallyIntegrable u volume)
    (hweak : ∀ φ : TestFunction U ℝ ⊤, ∀ a : E d,
      (∫ x, u x * fderiv ℝ (φ : E d → ℝ) x a) = 0) :
    ∃ b : ℝ, ∀ᵐ x ∂volume.restrict (U : Set (E d)), u x = b := by
  have hr : Tendsto (fun n => (densityMollifier d n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hratio (n : ℕ) : (densityMollifier d n).rOut ≤ 2 * (densityMollifier d n).rIn := by
    simp only [densityMollifier]
    linarith
  let F (n : ℕ) := u ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (densityMollifier d n).normed volume
  have hDiff (n : ℕ) : Differentiable ℝ (F n) :=
    ((densityMollifier d n).hasCompactSupport_normed.contDiff_convolution_right _ hu
      ((densityMollifier d n).contDiff_normed (n := (⊤ : ℕ∞)))).differentiable (by simp)
  have hlim : ∀ᵐ x : E d, Tendsto (fun n => F n x) atTop (𝓝 (u x)) := by
    simpa only [F, LipschitzMollification.scalar_convolution_flip] using
      ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
        hr (Eventually.of_forall hratio) hu
  let V := {x ∈ (U : Set (E d)) | Tendsto (fun n => F n x) atTop (𝓝 (u x))}
  have hLip : LipschitzOnWith 0 u V := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    let S := segment ℝ x y
    have hS : S ⊆ (U : Set (E d)) := hconv.segment_subset hx.1 hy.1
    have hScompact : IsCompact S := by
      change IsCompact (segment ℝ x y)
      rw [segment_eq_image]
      exact isCompact_Icc.image
        (((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const))
    obtain ⟨δ,hδ,hSδ⟩ := hScompact.exists_cthickening_subset_open U.isOpen hS
    apply le_of_tendsto (hx.2.dist hy.2)
    filter_upwards [hr.eventually (gt_mem_nhds hδ)] with n hn
    have hbound (z : E d) (hz : z ∈ S) : ‖fderiv ℝ (F n) z‖₊ ≤ 0 := by
      have hball : closedBall z (densityMollifier d n).rOut ⊆ (U : Set (E d)) := by
        intro w hw
        exact hSδ (mem_cthickening_of_dist_le w z δ S hz ((mem_closedBall.mp hw).trans hn.le))
      have hz' : fderiv ℝ (F n) z = 0 :=
        mollified_derivative_zero U u hu hweak (densityMollifier d n) z hball
      simp [hz']
    have hFn := (convex_segment (𝕜 := ℝ) x y).lipschitzOnWith_of_nnnorm_fderiv_le
      (fun z _ => hDiff n z) hbound
    exact hFn.dist_le_mul x (left_mem_segment ℝ x y) y (right_mem_segment ℝ x y)
  obtain ⟨g,hg,he⟩ := hLip.extend_real
  refine ⟨g 0,(ae_restrict_iff' U.isOpen.measurableSet).mpr ?_⟩
  filter_upwards [hlim] with x hx hxU
  have hd : dist (g x) (g 0) ≤ 0 := by
    simpa using hg.dist_le_mul x 0
  exact (he ⟨hxU,hx⟩).trans (dist_eq_zero.mp (le_antisymm hd dist_nonneg))

theorem ae_constant_of_test {c : E d} {r : ℝ} (hr : 0 < r) (u : E d → ℝ)
    (hu : Integrable u volume)
    (hweak : ∀ φ : TestFunction (⟨ball c r,isOpen_ball⟩ : TopologicalSpace.Opens (E d)) ℝ ⊤,
      ∀ a : E d, (∫ x, u x * fderiv ℝ (φ : E d → ℝ) x a) = 0) :
    ∃ b : ℝ, ∀ᵐ x ∂volume.restrict (ball c r), u x = b :=
  ae_constant_of_convex_tests ⟨ball c r,isOpen_ball⟩ (convex_ball c r)
    u hu.locallyIntegrable hweak

end RitzPk.Completion.Geometry.Intrinsic
