import RitzPk.TaylorV5Nodal
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Tactic
import RitzMain.Realization.PhysicalMeshInterpolationError
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace RitzPk.PlanarV5.Regular
open RitzMain.Analysis.Sobolev Set Filter MeasureTheory Metric InnerProductSpace
open scoped Classical Topology Distributions ContDiff ENNReal
local notation "V" => E 2
local notation "B" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => RitzPk.directional
local notation "lap" => RitzPk.polynomialLaplacian
variable {Ω : TopologicalSpace.Opens V} {f g : V → ℝ} {x : V}

open Polygon
variable {S : Set V} {y : V}
local notation "I" => Icc (0:ℝ) 1
open RitzMain.Geometry AffineInterpolation
variable {ι : Type} [Fintype ι] (b : AffineBasis ι ℝ V)
local notation "T" => convexHull ℝ (Set.range b)

theorem value_fit (hf : ContDiff ℝ ∞ f) :
    (∫ x in T, (linearFit b f x - f x)^2) ≤
      (Fintype.card ι:ℝ) * (diam T^4 * ∫ x in T, hsquare f x) := by
  have hc : Continuous (linearFit b f) := (linearFit b f).continuous_of_finiteDimensional
  refine le_trans ?_ (err_integral b hf)
  apply integral_mono_ae (((hc.sub hf.continuous).pow 2).continuousOn.integrableOn_compact
    (tri_compact b)) ((err_cont b hf).continuousOn.integrableOn_compact (tri_compact b))
  filter_upwards [ae_restrict_mem (tri_compact b).measurableSet] with x hx
  exact (nodal_sq b f hx).1

theorem grad_fit_cont (hf : ContDiff ℝ ∞ f) :
    Continuous (fun x => ‖fderiv ℝ (linearFit b f) x - fderiv ℝ f x‖^2) := by
  simp only [linearFit,nodal_fderiv]
  exact (continuous_const.sub (hf.continuous_fderiv (by simp))).norm.pow 2

theorem derivative_fit (hf : ContDiff ℝ ∞ f) {κ : ℝ} (hr : 0 < physicalInradius T)
    (hk : diam T / physicalInradius T ≤ κ) :
    (∫ x in T, ‖fderiv ℝ (linearFit b f) x - fderiv ℝ f x‖^2) ≤
      (Fintype.card ι:ℝ)^3 * κ^2 * diam T^2 * ∫ x in T, hsquare f x := by
  have hi := (err_cont b hf).continuousOn.integrableOn_compact (tri_compact b) (μ:=volume)
  have h : (∫ x in T, ‖fderiv ℝ (linearFit b f) x - fderiv ℝ f x‖^2) ≤
      ∫ x in T, amp b^2 * errSum b f x := by
    apply integral_mono_ae ((grad_fit_cont b hf).continuousOn.integrableOn_compact
      (tri_compact b)) (hi.const_mul _)
    filter_upwards [ae_restrict_mem (tri_compact b).measurableSet] with x hx
    exact (nodal_sq b f hx).2
  rw [integral_const_mul] at h
  refine h.trans ((mul_le_mul_of_nonneg_left (err_integral b hf) (sq_nonneg _)).trans ?_)
  have ha : 0 ≤ amp b := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hh : amp b * diam T ≤ (Fintype.card ι:ℝ) * κ :=
    sum_coordDerivative_mul_diam_le_of_shape b hr hk
  have hj : 0 ≤ ∫ x in T, hsquare f x := integral_nonneg (hsquare_nn f)
  have hh2 := pow_le_pow_left₀ (mul_nonneg ha diam_nonneg) hh 2
  have hm := mul_le_mul_of_nonneg_right hh2 (show 0 ≤ (Fintype.card ι:ℝ) * diam T ^2 *
      ∫ x in T, hsquare f x by positivity)
  linarith only [hm]

theorem triangle (h3 : Fintype.card ι = 3) (hf : ContDiff ℝ ∞ f) {κ : ℝ}
    (hr : 0 < physicalInradius T) (hk : diam T / physicalInradius T ≤ κ) :
    (∫ x in T, (linearFit b f x - f x)^2) +
      diam T^2 * (∫ x in T, ‖gradient (linearFit b f) x - gradient f x‖^2) ≤
      (3+27*κ^2)*diam T^4 * ∫ x in T, hsquare f x := by
  have hv := value_fit b hf
  have hd := derivative_fit b hf hr hk
  have he (x : V) : ‖gradient (linearFit b f) x - gradient f x‖ =
      ‖fderiv ℝ (linearFit b f) x - fderiv ℝ f x‖ := by
    rw [gradient,gradient,← map_sub,LinearIsometryEquiv.norm_map]
  simp only [he]
  rw [h3] at hv hd
  norm_num only at hv hd
  linear_combination hv + diam T ^2 * hd

end RitzPk.PlanarV5.Regular
