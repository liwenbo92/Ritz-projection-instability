import RitzPk.Completion.Planar.Trace
import Mathlib.LinearAlgebra.Matrix.Trace

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Planar

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

def coefficientTrace {X : Type*} [AddCommGroup X] [Module ℝ X]
    [FiniteDimensional ℝ X] (T : Module.End ℝ X) : ℝ :=
  Matrix.trace (LinearMap.toMatrix (Module.finBasis ℝ X)
    (Module.finBasis ℝ X) T)

def physicalTraceDefect (R : PhysicalModel alpha p) (hk : 0 < k) : ℝ :=
  ((Module.finrank ℝ (PlanarState k alpha) : ℝ)-
    coefficientTrace (X := PlanarState k alpha) (coordinateAggregate R hk))/p.epsilon

end RitzPk.Completion.Planar
