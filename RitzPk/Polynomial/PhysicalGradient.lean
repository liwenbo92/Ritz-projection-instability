import RitzPk.Polynomial.AffineSubstitution
import RitzMain.Analysis.AffineCellGradient
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! Actual Euclidean gradients of smooth polynomial representatives.
The local integration-by-parts step first uses a genuine compact cutoff;
a polynomial is not assumed globally Lipschitz or globally L². -/
noncomputable section
set_option autoImplicit false
open scoped Topology

namespace RitzPk
open RitzMain.Analysis.Sobolev MeasureTheory Set Filter Metric
open scoped Distributions ENNReal

variable {d : ℕ}

/-- Mathlib's gradient is the Riesz vector on the very same Euclidean type
as the trusted weak gradient. -/
theorem physicalGradient_inner (f : E d → ℝ) (x v : E d) :
    inner ℝ (gradient f x) v = fderiv ℝ f x v := by
  simp only [inner_gradient_left]

theorem polynomialGradient_continuous {k : ℕ} {f : E d → ℝ} (hf : f ∈ totalDegreeSpace d k) :
    Continuous (gradient f) := by
  have hc : ContDiff ℝ 1 f := (totalDegree_contDiff hf).of_le (by simp)
  exact (InnerProductSpace.toDual ℝ (E d)).symm.continuous.comp
    (hc.continuous_fderiv (by norm_num))

theorem degreeOne_gradient_eq_affine (a : E d →ᵃ[ℝ] ℝ) (x : E d) :
    gradient a x = affineRieszGradient a := affine_gradient_eq_riesz a x

/-- The complete algebraic gradient identity for one affine function. -/
theorem affineFunction_gradient (a : ℝ) (L : E d →L[ℝ] ℝ) (x : E d) :
    gradient (fun y => a + L y) x = (InnerProductSpace.toDual ℝ (E d)).symm L := by
  unfold gradient
  rw [affine_fderiv]

/-- Localize any C¹ function to a compact ball containing the support of
one test. Both the value and the derivative are unchanged there. -/
theorem smooth_integral_gradient_test (f : E d → ℝ) (hf : ContDiff ℝ 1 f)
    (φ : TestFunction (⊤ : TopologicalSpace.Opens (E d)) ℝ ⊤) (v : E d) :
    (∫ x : E d, f x * fderiv ℝ φ x v) =
      -(∫ x : E d, inner ℝ (gradient f x) v * φ x) := by
  have hK : IsCompact (tsupport (φ : E d → ℝ)) := φ.hasCompactSupport
  obtain ⟨R,hR,hbound⟩ := hK.isBounded.exists_pos_norm_le
  let b : ContDiffBump (0 : E d) := ⟨R+1,R+2,by linarith,by linarith⟩
  let g : E d → ℝ := fun x => b x * f x
  have hg : ContDiff ℝ 1 g := (b.contDiff : ContDiff ℝ 1 (b : E d → ℝ)).mul hf
  have hgs : HasCompactSupport g := b.hasCompactSupport.mul_right
  obtain ⟨C,hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hgs hg (by simp)
  have hnear (x : E d) (hx : x ∈ tsupport (φ : E d → ℝ)) : g =ᶠ[𝓝 x] f := by
    have hxball : x ∈ Metric.ball (0 : E d) (R+1) := by
      rw [Metric.mem_ball, dist_zero_right]
      linarith [hbound x hx]
    filter_upwards [isOpen_ball.mem_nhds hxball] with y hy
    have hb : b y = 1 := b.one_of_mem_closedBall (ball_subset_closedBall hy)
    simp [g,hb]
  have hleft : (∫ x : E d, f x * fderiv ℝ φ x v) =
      ∫ x : E d, g x * fderiv ℝ φ x v := by
    apply integral_congr_ae
    filter_upwards [] with x
    by_cases hx : x ∈ tsupport (φ : E d → ℝ)
    · rw [(hnear x hx).eq_of_nhds]
    · rw [fderiv_of_notMem_tsupport ℝ hx]
      simp
  have hright : (∫ x : E d, inner ℝ (gradient g x) v * φ x) =
      ∫ x : E d, inner ℝ (gradient f x) v * φ x := by
    apply integral_congr_ae
    filter_upwards [] with x
    by_cases hx : x ∈ tsupport (φ : E d → ℝ)
    · simp only [inner_gradient_left, (hnear x hx).fderiv_eq]
    · rw [image_eq_zero_of_notMem_tsupport hx]
      simp
  rw [hleft, ← hright]
  exact RitzMain.Analysis.WeakGradient.integral_gradient_test hC ⊤ φ v

theorem weakGradient_eq_smoothGradient_ae_on (q : GraphL2 d)
    (hq : HasWeakGradientL2 q) {U : Set (E d)} (hU : IsOpen U)
    (p : E d → ℝ) (hp : ContDiff ℝ 1 p) (hvalue : q.1 =ᵐ[volume.restrict U] p) :
    q.2 =ᵐ[volume.restrict U] gradient p := by
  have hpc : Continuous (gradient p) :=
    (InnerProductSpace.toDual ℝ (E d)).symm.continuous.comp (hp.continuous_fderiv (by norm_num))
  have hploc : LocallyIntegrable (gradient p) volume := hpc.locallyIntegrable (μ := volume)
  have hlocal : LocallyIntegrable (fun x : E d => q.2 x - gradient p x) volume :=
    (gradientL2_locallyIntegrable q.2).sub hploc
  have hzero : ∀ᵐ x ∂(volume : Measure (E d)), x ∈ U → q.2 x - gradient p x = 0 := by
    apply hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hlocal.locallyIntegrableOn U)
    intro f hf hcompact hsupport
    let φ : TestFunction (⊤ : TopologicalSpace.Opens (E d)) ℝ ⊤ :=
      ⟨f, hf, hcompact, by intro x hx; trivial⟩
    have hqint : Integrable (fun x : E d => f x • q.2 x) volume :=
      (gradientL2_locallyIntegrable q.2).integrable_smul_left_of_hasCompactSupport hf.continuous hcompact
    have hpint : Integrable (fun x : E d => f x • gradient p x) volume :=
      hploc.integrable_smul_left_of_hasCompactSupport hf.continuous hcompact
    have hvec : (∫ x : E d, f x • q.2 x) = ∫ x : E d, f x • gradient p x := by
      apply ext_inner_left ℝ
      intro v
      rw [← integral_inner hqint v, ← integral_inner hpint v]
      have hqweak := (hasWeakGradientL2_iff_integral q).mp hq φ v
      have hpweak := smooth_integral_gradient_test p hp φ v
      change (∫ x : E d, q.1 x * fderiv ℝ f x v) =
        -(∫ x : E d, inner ℝ (q.2 x) v * f x) at hqweak
      change (∫ x : E d, p x * fderiv ℝ f x v) =
        -(∫ x : E d, inner ℝ (gradient p x) v * f x) at hpweak
      have hleft : (∫ x : E d, q.1 x * fderiv ℝ f x v) =
          ∫ x : E d, p x * fderiv ℝ f x v := by
        apply integral_congr_ae
        filter_upwards [(ae_restrict_iff' hU.measurableSet).mp hvalue] with x hx
        by_cases hxU : x ∈ U
        · rw [hx hxU]
        · rw [fderiv_of_notMem_tsupport ℝ (fun h => hxU (hsupport h))]
          simp
      have hgrad : (∫ x : E d, inner ℝ (q.2 x) v * f x) =
          ∫ x : E d, inner ℝ (gradient p x) v * f x := by linarith
      simpa only [real_inner_smul_right, real_inner_comm v, mul_comm] using hgrad
    simp_rw [smul_sub]
    rw [integral_sub hqint hpint, hvec, sub_self]
  apply (ae_restrict_iff' hU.measurableSet).mpr
  filter_upwards [hzero] with x hx hxU
  exact sub_eq_zero.mp (hx hxU)

theorem H01_gradient_eq_polynomialGradient_ae_on (Ω : TopologicalSpace.Opens (E d))
    (u : H01 Ω) {U : Set (E d)} (hU : IsOpen U) {k : ℕ} (c : Coefficients d k)
    (hvalue : H01_value Ω u =ᵐ[volume.restrict U] evalPolynomial c) :
    H01_gradient Ω u =ᵐ[volume.restrict U] gradient (evalPolynomial c) :=
  weakGradient_eq_smoothGradient_ae_on u.val (H01_hasWeakGradientL2 Ω u.property) hU
    (evalPolynomial c) ((evalPolynomial_contDiff c).of_le (by simp)) hvalue

end RitzPk
