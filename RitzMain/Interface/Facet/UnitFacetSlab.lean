import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import RitzMain.Analysis.UpperConeEnergy

noncomputable section
set_option autoImplicit false

namespace RitzMain.Analysis.Sobolev
open MeasureTheory Set

abbrev FacetBase (m : ℕ) := EuclideanSpace ℝ (Fin m)
abbrev FacetAmbient (m : ℕ) := WithLp 2 (FacetBase m × ℝ)

end RitzMain.Analysis.Sobolev
