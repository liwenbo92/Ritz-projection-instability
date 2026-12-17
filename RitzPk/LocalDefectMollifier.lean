import RitzPk.Completion.Core.InverseNeighborBallOscillation

/-! Quantitative oscillation from normalized convolution on actual balls.
The support of the kernel has volume proportional to the d-th power of
its radius. Cauchy--Schwarz on that support saves half the exponent. -/

noncomputable section
set_option autoImplicit false

namespace RitzPk.LocalDefect
open RitzMain.Analysis.Sobolev Set MeasureTheory Metric Filter
open Completion.CoordinateNecessity
open scoped Classical NNReal ENNReal Convolution Topology

variable {d : ℕ}

/-- The square of the gradient mass on a compact set is bounded by its
volume times its actual gradient energy. -/
theorem gradient_mass_square {f : E d → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f)
    {S : Set (E d)} (hS : IsCompact S) (hV : 0 < volume.real S) :
    (∫ x in S, ‖fderiv ℝ f x‖)^2 ≤ volume.real S * (∫ x in S, ‖fderiv ℝ f x‖^2) := by
  letI : IsFiniteMeasure (volume.restrict S) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hS.measure_lt_top⟩
  let A := ∫ x in S, ‖fderiv ℝ f x‖
  let V := volume.real S
  let E₀ := ∫ x in S, ‖fderiv ℝ f x‖^2
  have hi := lipschitz_derivative_integrableOn_compact hf hS
  have hi2 := lipschitz_derivative_sq_integrableOn_compact hf hS
  have hbound : (2*A*V)*A ≤ V^2*E₀ + V*A^2 := by
    calc
      _ = ∫ x in S, (2*A*V)*‖fderiv ℝ f x‖ := (integral_const_mul _ _).symm
      _ ≤ ∫ x in S, V^2*‖fderiv ℝ f x‖^2 + A^2 := by
        apply integral_mono_ae (hi.const_mul _)
          ((hi2.const_mul (V^2)).add (integrable_const (A^2)))
        filter_upwards with x
        change 2*A*V*‖fderiv ℝ f x‖ ≤ V^2*‖fderiv ℝ f x‖^2 + A^2
        linarith only [sq_nonneg (V*‖fderiv ℝ f x‖-A)]
      _ = _ := by
        rw [integral_add (hi2.const_mul (V^2)) (integrable_const (A^2)),integral_const_mul]
        simp only [integral_const,Measure.real,Measure.restrict_apply_univ,smul_eq_mul,V,E₀]
  change A^2 ≤ V*E₀
  apply le_of_mul_le_mul_left _ (show 0 < V from hV)
  linarith only [hbound]

/-- Constant in the volume of the outer support ball. -/
def ballVolume (d : ℕ) (ρ : ℝ) : ℝ := ρ^d * volume.real (ball (0 : E d) 1)

theorem ballVolume_pos (d : ℕ) {ρ : ℝ} (hρ : 0 < ρ) : 0 < ballVolume d ρ := by
  have hp : 0 < volume (ball (0 : E d) 1) := measure_ball_pos volume _ zero_lt_one
  exact mul_pos (pow_pos hρ d) (ENNReal.toReal_pos hp.ne' measure_ball_lt_top.ne)

theorem smoothing_volume (z : E d) {p ρ h : ℝ} (hp : 0 < p) (hρ : 0 < ρ) (hh : 0 < h) :
    volume.real (closedBall z (p^2*ρ*h)) = ballVolume d ρ * (p^d)^2 * h^d := by
  rw [Measure.addHaar_real_closedBall volume z (by positivity),finrank_euclideanSpace_fin]
  unfold ballVolume
  rw [mul_pow,mul_pow,← pow_mul, mul_comm 2 d,pow_mul]
  ring

/-- Convolving at radius `p² ρ h` costs only `p⁻ᵈ` times the normalized
gradient energy norm. The kernel estimate is applied on its own support. -/
theorem derivative_bound {p ρ h q : ℝ} (hp : 0 < p) (hρ : 0 < ρ) (hh : 0 < h)
    (hq : 0 ≤ q) {f : E d → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f)
    (φ : ContDiffBump (0 : E d)) (hout : φ.rOut = p^2*ρ*h) (hin : φ.rOut ≤ 2*φ.rIn)
    (z : E d) (henergy : (∫ w in closedBall z (p^2*ρ*h), ‖fderiv ℝ f w‖^2) ≤ h^d*q^2) :
    ‖fderiv ℝ (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] φ.normed volume) z‖ ≤
      (2^d*(ballVolume d ρ + 1) / ballVolume d ρ) * (q / p^d) := by
  let S := closedBall z (p^2*ρ*h)
  let V := ballVolume d ρ
  let M := (2:ℝ)^d / (V * (p^d)^2 * h^d)
  let D := ∫ w in S, ‖fderiv ℝ f w‖
  have hV : 0 < V := ballVolume_pos d hρ
  have hvol : volume.real S = V * (p^d)^2 * h^d := smoothing_volume z hp hρ hh
  have hv : 0 < volume.real S := by rw [hvol]; positivity
  have hmass : D ≤ (V+1)*p^d*h^d*q := by
    have hD : 0 ≤ D := integral_nonneg fun _ => norm_nonneg _
    apply (sq_le_sq₀ hD (by positivity)).mp
    calc
      _ ≤ volume.real S * (∫ w in S, ‖fderiv ℝ f w‖^2) :=
        gradient_mass_square hf (isCompact_closedBall _ _) hv
      _ ≤ volume.real S * (h^d*q^2) := mul_le_mul_of_nonneg_left henergy hv.le
      _ = V*(p^d*h^d*q)^2 := by rw [hvol]; ring
      _ ≤ (V+1)^2*(p^d*h^d*q)^2 := mul_le_mul_of_nonneg_right
        (by nlinarith [sq_nonneg V]) (sq_nonneg _)
      _ = _ := by ring
  have hM : 0 ≤ M := by unfold M; positivity
  have hcap (w : E d) : ‖φ.normed volume w‖ ≤ M := by
    rw [Real.norm_eq_abs,abs_of_nonneg (φ.nonneg_normed (μ := volume) w)]
    have ht := φ.normed_le_div_measure_closedBall_rOut volume 2 hin w
    rw [finrank_euclideanSpace_fin,hout,smoothing_volume _ hp hρ hh] at ht
    exact ht
  have hball : ball z φ.rOut ⊆ S := by rw [hout]; exact ball_subset_closedBall
  calc
    _ ≤ M*D := normed_convolution_derivative_le_gradient_mass hf (isCompact_closedBall _ _)
      φ M hM hcap z hball
    _ ≤ M*((V+1)*p^d*h^d*q) := mul_le_mul_of_nonneg_left hmass hM
    _ = (2^d*(V+1)/V) * (q / p^d) := by
      unfold M
      field_simp

end RitzPk.LocalDefect
