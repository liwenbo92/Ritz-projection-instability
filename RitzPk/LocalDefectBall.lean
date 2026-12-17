import RitzPk.LocalDefectMollifier

/-! Compare values in the inner half of a physical ball. The Lipschitz
extension is used to form a convolution. Its measured energy is restricted
to the original physical ball. -/

noncomputable section
set_option autoImplicit false

namespace RitzPk.LocalDefect
open RitzMain.Analysis.Sobolev Set MeasureTheory Metric Filter
open Completion.CoordinateNecessity
open scoped Classical NNReal ENNReal Convolution Topology

variable {d : ℕ}

/-- The constant is independent of the length, normalized energy, smoothing
parameter, chosen representative and center of the physical ball. -/
theorem exists_ball_oscillation (ρ : ℝ) (hρ : 0 < ρ) (L : ℝ≥0) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ p : ℝ, 0 < p → p ≤ 1 →
      ∀ (z : E d) (h q : ℝ), 0 < h → 0 ≤ q → ∀ f : E d → ℝ,
      LipschitzOnWith (L*Real.toNNReal (1+q)) f (closedBall z (2*ρ*h)) →
      (∫ w in closedBall z (2*ρ*h), ‖fderiv ℝ f w‖^2) ≤ h^d*q^2 →
      ∀ x ∈ closedBall z (ρ*h), ∀ y ∈ closedBall z (ρ*h),
        |f x - f y| ≤ h*(A*(p^2 + q / p^d)) := by
  let V := ballVolume d ρ
  let B := 2^d*(V+1)/V
  have hV : 0 < V := ballVolume_pos d hρ
  have hB : 0 < B := by unfold B; positivity
  let A := 1 + 2*ρ*((L : ℝ) + B)
  have hL := L.coe_nonneg
  have hA : 1 ≤ A := le_add_of_nonneg_right (by positivity)
  refine ⟨A,hA,?_⟩
  intro p hp hp1 z h q hh hq f hf hE x hx y hy
  let r := p^2*ρ*h
  have hr : 0 < r := by unfold r; positivity
  have hrle : r ≤ ρ*h := by
    unfold r
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (pow_le_one₀ hp.le hp1) hρ.le).trans_eq (one_mul ρ)) hh.le
  let φ : ContDiffBump (0 : E d) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  obtain ⟨g,hg,he⟩ := hf.extend_real
  let F : E d → ℝ := g ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] φ.normed volume
  let T := closedBall z (2*ρ*h)
  let U := closedBall z (ρ*h)
  have hUT : U ⊆ T := closedBall_subset_closedBall (by nlinarith)
  have hEg : (∫ w in T, ‖fderiv ℝ g w‖^2) ≤ h^d*q^2 := by
    apply le_trans _ hE
    apply le_of_eq
    apply integral_congr_ae
    filter_upwards [derivative_ae_eq_of_eqOn_convex (convex_closedBall _ _) he] with w hw
    rw [hw]
  have hF : Differentiable ℝ F :=
    (φ.hasCompactSupport_normed.contDiff_convolution_right _
      (hg.continuous.locallyIntegrable (μ := volume))
      (φ.contDiff_normed (n := (⊤ : ℕ∞)))).differentiable (by simp)
  have hder (v : E d) (hv : v ∈ U) : ‖fderiv ℝ F v‖ ≤ B*(q / p^d) := by
    have hsub : closedBall v r ⊆ T := by
      intro w hw
      change dist w z ≤ 2*ρ*h
      have hwv : dist w v ≤ r := hw
      have hvz : dist v z ≤ ρ*h := hv
      linarith [dist_triangle w v z]
    apply derivative_bound hp hρ hh hq hg φ rfl (by change r ≤ 2*(r/2); linarith) v
    have hi := lipschitz_derivative_sq_integrableOn_compact hg
      (show IsCompact T from isCompact_closedBall _ _)
    exact (integral_mono_measure (Measure.restrict_mono_set volume hsub)
      (Eventually.of_forall (fun _ => sq_nonneg _)) hi).trans hEg
  have hmiddle : dist (F x) (F y) ≤ B*(q / p^d)*(2*ρ*h) := by
    have hLip := (convex_closedBall z (ρ*h)).lipschitzOnWith_of_nnnorm_fderiv_le
      (C := ⟨B*(q / p^d), by positivity⟩) (fun v _ => hF v) hder
    have hx' := mem_closedBall.mp hx
    have hy' := mem_closedBall.mp hy
    have hdist : dist x y ≤ 2*ρ*h := by linarith [dist_triangle_right x y z]
    exact (hLip.dist_le_mul _ hx _ hy).trans (mul_le_mul_of_nonneg_left hdist (by positivity))
  have hsmall (v : E d) (hv : v ∈ U) : dist (F v) (f v) ≤ (L:ℝ)*(1+q)*r := by
    rw [he (hUT hv)]
    have hd := lipschitz_normed_convolution_error hg φ v
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (by positivity : 0 ≤ 1+q)] at hd
    exact hd
  have hq' : p^2*q ≤ q / p^d := by
    apply (le_div_iff₀ (pow_pos hp d)).mpr
    calc
      _ ≤ 1*q*1 := mul_le_mul
        (mul_le_mul_of_nonneg_right (pow_le_one₀ hp.le hp1) hq)
        (pow_le_one₀ hp.le hp1) (pow_nonneg hp.le _) (by positivity)
      _ = q := by ring
  have hle : (L:ℝ)*(p^2*q) ≤ (L:ℝ)*(q / p^d) := mul_le_mul_of_nonneg_left hq' hL
  rw [← Real.dist_eq]
  calc
    _ ≤ (L:ℝ)*(1+q)*r + B*(q / p^d)*(2*ρ*h) + (L:ℝ)*(1+q)*r := by
      have hleft := hsmall x hx
      rw [dist_comm] at hleft
      linarith only [dist_triangle (f x) (F y) (f y), dist_triangle (f x) (F x) (F y),
        hleft,hmiddle,hsmall y hy]
    _ = h*(2*ρ*((L:ℝ)*p^2 + (L:ℝ)*(p^2*q) + B*(q / p^d))) := by unfold r; ring
    _ ≤ h*(2*ρ*((L:ℝ)*p^2 + (L:ℝ)*(q / p^d) + B*(q / p^d))) := by
      gcongr
    _ ≤ h*(A*(p^2 + q / p^d)) := by
      apply mul_le_mul_of_nonneg_left _ hh.le
      unfold A
      linarith only [show 0 ≤ 2*ρ*B*p^2 + p^2 + q / p^d by positivity]

end RitzPk.LocalDefect
