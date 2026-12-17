import RitzPk.PolyV5Trace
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

theorem dmul (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (a : V) :
    D a (f*g) = D a f * g + f * D a g := by
  ext y
  change fderiv ℝ (f*g) y a = _
  rw [((diff hf y).hasFDerivAt.mul (diff hg y).hasFDerivAt).fderiv]
  simp [directional,mul_comm,add_comm]

theorem lap_mul (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : V) :
    lap (f*g) x = lap f x * g x + f x * lap g x + 2 * fderiv ℝ f x (gradient g x) := by
  rw [← inner_gradient_left,inner_gradients_eq_sum B]
  have aux (v : V) : D v (D v (f*g)) =
      D v (D v f)*g + D v f * D v g + (D v f * D v g + f * D v (D v g)) := by
    have h1 : ContDiff ℝ ∞ (D v f * g) := (smoothD hf v).mul hg
    have h2 : ContDiff ℝ ∞ (f * D v g) := hf.mul (smoothD hg v)
    rw [dmul hf hg,directional_add v (diff h1) (diff h2),dmul (smoothD hf v) hg,dmul hf (smoothD hg v)]
  simp only [polynomialLaplacian,basisLaplacian,Finset.sum_apply,Fin.sum_univ_two,
    aux,Pi.add_apply,Pi.mul_apply]
  ring

end RitzPk.PlanarV5.Regular
