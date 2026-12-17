import RitzPk.TaylorV5Dilate
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Tactic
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

theorem rem_cont (hf : ContDiff ℝ ∞ f) (y : V) : Continuous (rem f y) :=
  (continuous_const.sub hf.continuous).sub
    ((hf.continuous_fderiv (by simp)).clm_apply (continuous_const.sub continuous_id))

theorem rem_bound (hf : ContDiff ℝ ∞ f) (hc : IsCompact S) (hx : x ∈ S) (hy : y ∈ S) :
    rem f y x ^2 ≤ diam S^4 * ∫ t in I, along (hsquare f) y x t := by
  let v := x-y
  have hd : ‖v‖ ≤ diam S := by
    rw [show ‖v‖ = dist x y from (dist_eq_norm _ _).symm]
    exact dist_le_diam_of_mem hc.isBounded hx hy
  have hr : Continuous (ray y x) := by unfold ray; fun_prop
  have h1 : Continuous (fun t => t * D v (D v f) (ray y x t)) :=
    continuous_id.mul ((smoothD (smoothD hf v) v).continuous.comp hr)
  have h2 : Continuous (along (hsquare f) y x) :=
    (continuous_id.pow 2).mul ((hsquare_cont hf).comp hr)
  rw [ray_rem hf]
  refine (mean_square h1).trans ?_
  rw [← integral_const_mul]
  apply integral_mono ((h1.pow 2).continuousOn.integrableOn_compact isCompact_Icc)
    ((h2.continuousOn.integrableOn_compact isCompact_Icc).const_mul _)
  intro t
  change (t * D v (D v f) (ray y x t))^2 ≤ diam S ^4 * along (hsquare f) y x t
  rw [mul_pow,along,mul_left_comm (diam S ^4)]
  exact mul_le_mul_of_nonneg_left ((dir2_sq hf v _).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hd 4)
      (hsquare_nn _ _))) (sq_nonneg t)

theorem rem_sq (hf : ContDiff ℝ ∞ f) (hc : IsCompact S) (hs : Convex ℝ S) (hy : y ∈ S) :
    (∫ x in S, rem f y x ^2) ≤ diam S^4 * ∫ x in S, hsquare f x := by
  have hi := along_int hc (hsquare_cont hf) y
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (along_mass hc hs hy (hsquare_cont hf)
    (hsquare_nn f)) (pow_nonneg diam_nonneg 4))
  rw [← integral_const_mul]
  apply integral_mono_ae (((rem_cont hf y).pow 2).continuousOn.integrableOn_compact hc)
    (hi.integral_prod_left.const_mul _)
  filter_upwards [ae_restrict_mem hc.measurableSet] with x hx
  exact rem_bound hf hc hx hy

end RitzPk.PlanarV5.Regular
