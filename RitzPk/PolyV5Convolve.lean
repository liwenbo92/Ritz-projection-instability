import RitzPk.PolyV5Trace
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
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

open scoped Convolution
open ContinuousLinearMap MeasureTheory.Measure
variable {w : V → ℝ}

def conv (w f : V → ℝ) := w ⋆[lsmul ℝ ℝ,volume] f

theorem conv_eq (w f : V → ℝ) (x : V) :
    conv w f x = ∫ y, w y * f (x-y) := rfl

theorem conv_int (hw : LocallyIntegrable w volume) (hc : HasCompactSupport f)
    (hf : Continuous f) (x : V) : Integrable (fun y => w y * f (x-y)) :=
  hc.convolutionExists_right (lsmul ℝ ℝ) hw hf x

theorem conv_smooth (hw : LocallyIntegrable w volume) (hc : HasCompactSupport f)
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (conv w f) :=
  hc.contDiff_convolution_right (lsmul ℝ ℝ) hw hf

theorem conv_d (hw : LocallyIntegrable w volume) (hc : HasCompactSupport f)
    (hf : ContDiff ℝ ∞ f) (v : V) : D v (conv w f) = conv w (D v f) := by
  ext x
  have hi := (hc.fderiv ℝ).convolutionExists_right ((lsmul ℝ ℝ).precompR V)
    hw (hf.continuous_fderiv (by simp)) x
  rw [directional,conv,(hc.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hw
    (hf.of_le (by simp) : ContDiff ℝ 1 f) x).fderiv,convolution_def,
    ContinuousLinearMap.integral_apply hi]
  rfl

theorem compactD (hc : HasCompactSupport f) (v : V) : HasCompactSupport (D v f) := by
  refine (hc.fderiv ℝ).mono ?_
  intro y hy
  exact fun h => hy (by simp [directional,h])

theorem conv_lap (hw : LocallyIntegrable w volume) (hc : HasCompactSupport f)
    (hf : ContDiff ℝ ∞ f) (x : V) : lap (conv w f) x = ∫ y, w y * lap f (x-y) := by
  simp only [polynomialLaplacian,basisLaplacian,Finset.sum_apply,conv_d hw hc hf,
    conv_d hw (compactD hc _) (smoothD hf _),conv_eq,Finset.mul_sum]
  rw [integral_finsetSum]
  intro i _
  exact conv_int hw (compactD (compactD hc _) _)
    (smoothD (smoothD hf _) _).continuous x

end RitzPk.PlanarV5.Regular
