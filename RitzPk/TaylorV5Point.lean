import RitzPk.MirandaV5Regularity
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

def rem (f : V → ℝ) (y x : V) := f y - f x - fderiv ℝ f x (y-x)
def ray (y x : V) (t : ℝ) := y+t • (x-y)

theorem hsquare_cont (hf : ContDiff ℝ ∞ f) : Continuous (hsquare f) :=
  continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
    (smoothD (smoothD hf _) _).continuous.pow 2

theorem hsquare_nn (f : V → ℝ) (x : V) : 0 ≤ hsquare f x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem dir_sq (v : V) (f : V → ℝ) (x : V) :
    D v f x ^ 2 ≤ (∑ i, D (B i) f x ^ 2) * ‖v‖^2 := by
  have h := inner_gradients_eq_sum B f f x
  rw [real_inner_self_eq_norm_sq] at h
  simp only [← pow_two] at h
  rw [← h,← mul_pow]
  unfold directional
  rw [← inner_gradient_left,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) _

theorem dir2_sq (hf : ContDiff ℝ ∞ f) (v x : V) :
    D v (D v f) x ^ 2 ≤ ‖v‖^4 * hsquare f x := by
  refine (dir_sq v (D v f) x).trans ?_
  have h (i : Fin 2) : D (B i) (D v f) x ^2 ≤
      (∑ j, D (B i) (D (B j) f) x ^2) * ‖v‖^2 := by
    rw [mixed hf (B i) v]
    simpa only [mixed hf _ (B i)] using dir_sq v (D (B i) f) x
  have h1 := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)
  rw [← Finset.sum_mul] at h1
  refine (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)).trans (le_of_eq ?_)
  unfold hsquare
  ring

theorem ray_rem (hf : ContDiff ℝ ∞ f) (y x : V) :
    rem f y x = ∫ t in I, t * D (x-y) (D (x-y) f) (ray y x t) := by
  let v := x-y
  let l := ray y x
  have hl (t : ℝ) : HasDerivAt l v t := by
    simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const (x-y)).const_add y
  have h1 (t : ℝ) : HasDerivAt (f ∘ l) (D v f (l t)) t :=
    (diff hf _).hasFDerivAt.comp_hasDerivAt t (hl t)
  have h2 (t : ℝ) : HasDerivAt (D v f ∘ l) (D v (D v f) (l t)) t :=
    (diff (smoothD hf v) _).hasFDerivAt.comp_hasDerivAt t (hl t)
  have hd (t : ℝ) (_ : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun t => t * D v f (l t) - f (l t)) (t * D v (D v f) (l t)) t := by
    simpa [Function.comp_def] using! (((hasDerivAt_id' t).mul (h2 t)).sub (h1 t))
  have hc : Continuous l := continuous_iff_continuousAt.mpr fun t => (hl t).continuousAt
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (continuous_id.mul ((smoothD (smoothD hf v) v).continuous.comp hc) |>.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc] at he
  rw [he]
  simp [rem,directional,l,v,ray,map_sub]
  ring

theorem mean_square {p : ℝ → ℝ} (hp : Continuous p) :
    (∫ t in I, p t)^2 ≤ ∫ t in I, p t ^ 2 := by
  let m := ∫ t in I, p t
  have hi := hp.continuousOn.integrableOn_compact (isCompact_Icc (a:=(0:ℝ)) (b:=1)) (μ:=volume)
  have hi2 : IntegrableOn (fun t => p t ^2) I := (hp.pow 2).continuousOn.integrableOn_compact (isCompact_Icc (a:=(0:ℝ)) (b:=1)) (μ:=volume)
  have h : (∫ t in I, (2*m)*p t) ≤ ∫ t in I, p t ^ 2 + m^2 :=
    integral_mono (hi.const_mul _) (hi2.add (integrable_const _)) fun t =>
      show (2*m)*p t ≤ p t ^ 2 + m^2 by nlinarith [sq_nonneg (p t - m)]
  rw [integral_const_mul,integral_add hi2 (integrable_const _),setIntegral_const,
    Real.volume_real_Icc] at h
  norm_num at h
  unfold m at h
  linarith

end RitzPk.PlanarV5.Regular
