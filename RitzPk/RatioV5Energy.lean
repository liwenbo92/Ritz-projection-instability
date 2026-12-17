import RitzPk.RatioV5Projection
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace RitzPk.PlanarV5
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Filter Metric InnerProductSpace
open scoped Classical ENNReal Topology Distributions ContDiff
local notation "V" => E 2
local notation "B" => EuclideanSpace.basisFun (Fin 2) ℝ
variable {Ω : TopologicalSpace.Opens V} (M : BoundaryFittedMesh Ω)
local notation "T" => simplicialTopCells M.complex
local notation "cell" => simplicialTopCellHull M.complex
open LocalEnergy Completion
variable (hΩ : Bornology.IsBounded (Ω : Set V))
local notation "F" => simplicialFullPk Ω 1 M.complex
local notation "R" => meshRitz (by decide) Ω hΩ 1 M
local notation "H" => M.maxDiameter
local notation "L" => (1+|Real.log M.minDiameter|)

open Regular Regular.Polygon
def maxHessian (w : TestFunction Ω ℝ ⊤) :=
  ⨆ x : V, ‖iteratedFDeriv ℝ 2 w x‖

theorem hessian_majorant (w : TestFunction Ω ℝ ⊤) (x : V) :
    ‖iteratedFDeriv ℝ 2 w x‖ ≤ maxHessian w := by
  have hc : Continuous (fun y => ‖iteratedFDeriv ℝ 2 w y‖) :=
    (w.contDiff.continuous_iteratedFDeriv (m:=2) (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))).norm
  obtain ⟨C,hC⟩ := (w.hasCompactSupport.image_of_continuousOn hc.continuousOn).bddAbove
  refine le_ciSup (f:=fun y => ‖iteratedFDeriv ℝ 2 w y‖) ?_ x
  refine ⟨max C 0,?_⟩
  rintro _ ⟨y,rfl⟩
  by_cases h : y ∈ tsupport w
  · exact (hC ⟨y,h,rfl⟩).trans (le_max_left _ _)
  have he : iteratedFDeriv ℝ 2 w y = 0 := by
    by_contra hh
    exact h (support_iteratedFDeriv_subset 2 hh)
  dsimp only
  rw [he,norm_zero]
  exact le_max_right _ _

theorem hessian_nonneg (w : TestFunction Ω ℝ ⊤) : 0 ≤ maxHessian w :=
  (norm_nonneg _).trans (hessian_majorant w 0)

theorem lap_majorant (w : TestFunction Ω ℝ ⊤) (x : V) :
    ‖polynomialLaplacian w x‖ ≤ 2 * maxHessian w := by
  have hd (i : Fin 2) : ‖directional (B i) (directional (B i) w) x‖ ≤ maxHessian w := by
    rw [hess w.contDiff]
    have h := (ContinuousLinearMap.le_opNorm (fderiv ℝ (fderiv ℝ w) x (B i)) (B i)).trans
      (mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ w) x).le_opNorm (B i)) (norm_nonneg _))
    rw [(B).orthonormal.1 i,mul_one,mul_one] at h
    have h2 := hessian_majorant w x
    change ‖iteratedFDeriv ℝ (1+1) w x‖ ≤ _ at h2
    rw [← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_one] at h2
    exact h.trans h2
  simp only [polynomialLaplacian,basisLaplacian,Fin.sum_univ_two,Pi.add_apply,two_mul]
  exact (norm_add_le _ _).trans (add_le_add (hd _) (hd _))

theorem support_energy (w : TestFunction Ω ℝ ⊤) (hw : ∀ x, |w x| ≤ 1) :
    ‖H01_gradient Ω (H01_test Ω w)‖^2 ≤ 2 * maxHessian w * volume.real (tsupport w) := by
  have he : ‖H01_gradient Ω (H01_test Ω w)‖^2 =
      -(∫ x, polynomialLaplacian w x * w x) := by
    rw [← H01_dirichlet_self_eq_norm_gradient_sq,H01_dirichlet,L2.inner_def]
    apply Eq.trans _ (smooth_test B w.contDiff Ω w)
    apply integral_congr_ae
    filter_upwards [testPairLinear_gradient_ae Ω w] with x hx
    change H01_gradient Ω (H01_test Ω w) x = gradient (w : V → ℝ) x at hx
    rw [hx]
  rw [he,← integral_neg]
  have hi : Integrable (fun x => -(polynomialLaplacian w x * w x)) volume :=
    ((lap_cont w.contDiff).mul w.contDiff.continuous).neg.integrable_of_hasCompactSupport
      (w.hasCompactSupport.mul_left.neg)
  have hj : Integrable ((tsupport w).indicator (fun _ => 2 * maxHessian w)) volume :=
    (integrableOn_const w.hasCompactSupport.measure_lt_top.ne).integrable_indicator
      (isClosed_tsupport _).measurableSet
  have ht := integral_mono hi hj (by
    intro x
    by_cases hx : x ∈ tsupport w
    · rw [Set.indicator_of_mem hx]
      apply (neg_le_abs _).trans
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hw x)).trans (lap_majorant w x)
    · simp [hx, (notMem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds])
  rw [integral_indicator (isClosed_tsupport _).measurableSet,setIntegral_const,
    smul_eq_mul,mul_comm] at ht
  exact ht

end RitzPk.PlanarV5
