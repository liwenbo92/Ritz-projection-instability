import RitzPk.TaylorV5Remainder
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

def errSum (f : V → ℝ) (x : V) := ∑ i, rem f (b i) x ^2
def amp := ∑ i, ‖coordDerivative b i‖
def linearFit (f : V → ℝ) := nodal b (f ∘ b)

theorem rem_root (f : V → ℝ) (x : V) (i : ι) : ‖rem f (b i) x‖ ≤ Real.sqrt (errSum b f x) := by
  rw [Real.norm_eq_abs,← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ => sq_nonneg (rem f (b j) x))
    (Finset.mem_univ i))

theorem nodal_sq (f : V → ℝ) (hx : x ∈ T) :
    (linearFit b f x - f x)^2 ≤ errSum b f x ∧
    ‖fderiv ℝ (linearFit b f) x - fderiv ℝ f x‖^2 ≤ (amp b)^2 * errSum b f x := by
  have hn : 0 ≤ errSum b f x := Finset.sum_nonneg fun i _ => sq_nonneg _
  constructor
  · rw [← sq_abs,← Real.norm_eq_abs,linearFit,nodal_error_eq_remainder b f x (fderiv ℝ f x)]
    exact (pow_le_pow_left₀ (norm_nonneg _) (nodal_norm_le b _ hx (rem_root b f x)) 2).trans_eq
      (Real.sq_sqrt hn)
  rw [linearFit,nodal_fderiv,nodalDerivative_sub_firstOrder b f x (fderiv ℝ f x)]
  have h := (nodalDerivative_norm_le b (fun i => rem f (b i) x)).trans
    (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (rem_root b f x i) (norm_nonneg _))
  rw [← Finset.sum_mul] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (by rw [mul_pow,Real.sq_sqrt hn]; rfl)

theorem err_cont (hf : ContDiff ℝ ∞ f) : Continuous (errSum b f) :=
  continuous_finsetSum _ fun _ _ => (rem_cont hf _).pow 2

theorem tri_compact : IsCompact T :=
  (finite_range b).isCompact_convexHull ℝ

theorem err_integral (hf : ContDiff ℝ ∞ f) :
    (∫ x in T, errSum b f x) ≤ (Fintype.card ι:ℝ) * (diam T^4 * ∫ x in T, hsquare f x) := by
  unfold errSum
  have hi (i : ι) (_ : i ∈ Finset.univ) : IntegrableOn (fun x => rem f (b i) x^2) T :=
    ((rem_cont hf _).pow 2).continuousOn.integrableOn_compact (tri_compact b)
  rw [integral_finsetSum _ hi]
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    (Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
      rem_sq hf (tri_compact b) (convex_convexHull ℝ _) (subset_convexHull ℝ _ (mem_range_self i)))

end RitzPk.PlanarV5.Regular
