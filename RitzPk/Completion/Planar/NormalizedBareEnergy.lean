import RitzPk.Completion.Planar.BellmanBase

/-! # Normalized bare energy on the full physical gauge space -/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

namespace PhysicalModel
variable (R : PhysicalModel alpha p) (hk : 0 < k)

def normalizedBareEnergy (U : R.geometry.Gauge R.traceGeometry k) : ℝ :=
  (p.u/p.epsilon)*(R.response k hk).bare U U

theorem normalizedBareEnergy_nonnegative (U : R.geometry.Gauge R.traceGeometry k) :
    0 ≤ R.normalizedBareEnergy hk U := mul_nonneg
  (div_nonneg R.positive.u_pos.le R.positive.epsilon_pos.le)
  (actionPositive_psd _ (R.response k hk).barePos U)

end PhysicalModel
end RitzPk.Completion.Planar
