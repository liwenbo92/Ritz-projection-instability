import RitzPk.Completion.Planar.BellmanBase

/-! # Exact stationary minimizer and velocity maps -/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set Filter
open scoped BigOperators Classical Topology

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

namespace PhysicalModel
variable (R : PhysicalModel alpha p) (hk : 0 < k)

def normalizedMinimizerLinear : PlanarState k alpha →ₗ[ℝ] R.geometry.Gauge R.traceGeometry k :=
  ((R.response k hk).lift (R.response k hk).stationaryResponse.S
    (R.response k hk).stationaryResponse.psd).comp (R.normalizedRoot hk)

@[simp] theorem normalizedMinimizerLinear_apply (x : PlanarState k alpha) :
    R.normalizedMinimizerLinear hk x=R.normalizedMinimizer hk x := rfl

private def scaledDifference {X : Type*} [AddCommGroup X] [Module ℝ X]
    (c : ℝ) (f : Module.End ℝ X) : Module.End ℝ X := c • (f - LinearMap.id)

def normalizedMinimizerVelocityLinear : Module.End ℝ (PlanarState k alpha) :=
  scaledDifference (X := PlanarState k alpha) p.epsilon⁻¹ ((R.normalizedTrace hk).comp
    (((R.response k hk).child (R.childIndex 0)).comp (R.normalizedMinimizerLinear hk)))

@[simp] theorem normalizedMinimizerVelocityLinear_apply (x : PlanarState k alpha) :
    R.normalizedMinimizerVelocityLinear hk x=
      R.normalizedCentralVelocity hk x (R.normalizedMinimizer hk x) := rfl

end PhysicalModel

end RitzPk.Completion.Planar
