import RitzMain.Analysis.FullAffineP1Space

noncomputable section
set_option autoImplicit false

namespace RitzMain.Analysis.Sobolev
open MeasureTheory Set
open scoped Distributions NNReal ENNReal

variable {d : ℕ}

/-- The actual Euclidean Riesz vector of the linear part of an affine map. -/
def affineRieszGradient (a : E d →ᵃ[ℝ] ℝ) : E d :=
  (InnerProductSpace.toDual ℝ (E d)).symm a.linear.toContinuousLinearMap

/-- The derivative is derived from the actual affine decomposition. -/
theorem affine_hasFDerivAt (a : E d →ᵃ[ℝ] ℝ) (x : E d) :
    HasFDerivAt a a.linear.toContinuousLinearMap x := by
  have hfun : (a : E d → ℝ) = fun y => a 0 + a.linear.toContinuousLinearMap y := by
    funext y
    change a y = a 0 + a.linear y
    simpa only [Pi.add_apply, add_comm] using congrFun a.decomp y
  rw [hfun]
  exact a.linear.toContinuousLinearMap.hasFDerivAt.const_add (a 0)

/-- Mathlib's actual Fréchet gradient is the displayed constant Riesz vector. -/
theorem affine_gradient_eq_riesz (a : E d →ᵃ[ℝ] ℝ) (x : E d) :
    gradient a x = affineRieszGradient a := by
  unfold gradient affineRieszGradient
  rw [(affine_hasFDerivAt a x).fderiv]

/-- Affine integration by parts uses global Lipschitz continuity, not L2
membership of the affine function on the whole ambient space. -/
theorem affine_integral_gradient_test (a : E d →ᵃ[ℝ] ℝ)
    (φ : TestFunction (⊤ : TopologicalSpace.Opens (E d)) ℝ ⊤) (v : E d) :
    (∫ x : E d, a x * fderiv ℝ φ x v) =
      -(∫ x : E d, inner ℝ (affineRieszGradient a) v * φ x) := by
  obtain ⟨C, hC⟩ := a.lipschitzWith_of_finiteDimensional
  simpa only [affine_gradient_eq_riesz] using
    WeakGradient.integral_gradient_test hC ⊤ φ v

/-- Local affine identification for an actual ambient L2 weak-gradient pair.
No boundedness, convexity, regularity or nonemptiness is required of U. -/
theorem weakGradient_eq_affineRieszGradient_ae_on (q : GraphL2 d)
    (hq : HasWeakGradientL2 q) {U : Set (E d)} (hU : IsOpen U)
    (a : E d →ᵃ[ℝ] ℝ) (hvalue : q.1 =ᵐ[volume.restrict U] a) :
    q.2 =ᵐ[volume.restrict U] (fun _ => affineRieszGradient a) := by
  have hlocal : LocallyIntegrable (fun x : E d => q.2 x - affineRieszGradient a) volume :=
    (gradientL2_locallyIntegrable q.2).sub (locallyIntegrable_const _)
  have hzero : ∀ᵐ x ∂(volume : Measure (E d)),
      x ∈ U → q.2 x - affineRieszGradient a = 0 := by
    apply hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hlocal.locallyIntegrableOn U)
    intro f hf hcompact hsupport
    let φ : TestFunction (⊤ : TopologicalSpace.Opens (E d)) ℝ ⊤ :=
      ⟨f, hf, hcompact, by intro x hx; trivial⟩
    have hqint : Integrable (fun x : E d => f x • q.2 x) volume :=
      (gradientL2_locallyIntegrable q.2).integrable_smul_left_of_hasCompactSupport
        hf.continuous hcompact
    have haint : Integrable (fun x : E d => f x • affineRieszGradient a) volume :=
      (locallyIntegrable_const (affineRieszGradient a)).integrable_smul_left_of_hasCompactSupport
        hf.continuous hcompact
    have hvec : (∫ x : E d, f x • q.2 x) =
        ∫ x : E d, f x • affineRieszGradient a := by
      apply ext_inner_left ℝ
      intro v
      rw [← integral_inner hqint v, ← integral_inner haint v]
      have hqweak := (hasWeakGradientL2_iff_integral q).mp hq φ v
      have haweak := affine_integral_gradient_test a φ v
      change (∫ x : E d, q.1 x * fderiv ℝ f x v) =
        -(∫ x : E d, inner ℝ (q.2 x) v * f x) at hqweak
      change (∫ x : E d, a x * fderiv ℝ f x v) =
        -(∫ x : E d, inner ℝ (affineRieszGradient a) v * f x) at haweak
      have hleft : (∫ x : E d, q.1 x * fderiv ℝ f x v) =
          ∫ x : E d, a x * fderiv ℝ f x v := by
        apply integral_congr_ae
        filter_upwards [(ae_restrict_iff' hU.measurableSet).mp hvalue] with x hx
        by_cases hxU : x ∈ U
        · rw [hx hxU]
        · rw [fderiv_of_notMem_tsupport ℝ (fun h => hxU (hsupport h))]
          simp
      have hgrad : (∫ x : E d, inner ℝ (q.2 x) v * f x) =
          ∫ x : E d, inner ℝ (affineRieszGradient a) v * f x := by
        linarith
      simpa only [real_inner_smul_right, real_inner_comm v, mul_comm] using hgrad
    simp_rw [smul_sub]
    rw [integral_sub hqint haint, hvec, sub_self]
  apply (ae_restrict_iff' hU.measurableSet).mpr
  filter_upwards [hzero] with x hx hxU
  exact sub_eq_zero.mp (hx hxU)

/-- Equivalent output in terms of the actual Fréchet gradient of a. -/
theorem weakGradient_eq_affineGradient_ae_on (q : GraphL2 d)
    (hq : HasWeakGradientL2 q) {U : Set (E d)} (hU : IsOpen U)
    (a : E d →ᵃ[ℝ] ℝ) (hvalue : q.1 =ᵐ[volume.restrict U] a) :
    q.2 =ᵐ[volume.restrict U] gradient a := by
  filter_upwards [weakGradient_eq_affineRieszGradient_ae_on q hq hU a hvalue] with x hx
  rw [affine_gradient_eq_riesz]
  exact hx

/-- The same literal physical-cell conclusion for the genuine H01 closure. -/
theorem H01_gradient_eq_affineRieszGradient_ae_on
    (Ω : TopologicalSpace.Opens (E d)) (u : H01 Ω)
    {U : Set (E d)} (hU : IsOpen U) (a : E d →ᵃ[ℝ] ℝ)
    (hvalue : H01_value Ω u =ᵐ[volume.restrict U] a) :
    H01_gradient Ω u =ᵐ[volume.restrict U] (fun _ => affineRieszGradient a) :=
  weakGradient_eq_affineRieszGradient_ae_on u.val (H01_hasWeakGradientL2 Ω u.property)
    hU a hvalue

end RitzMain.Analysis.Sobolev
