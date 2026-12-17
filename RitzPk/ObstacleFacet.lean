import RitzPk.ObstacleWidth

noncomputable section
set_option autoImplicit false

namespace RitzPk.Obstacle
open Set Metric RitzMain.Analysis.Sobolev RitzMain.Geometry ResolvedDomain
open scoped Classical Topology

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}

theorem coordinate_le (x : E d) (i : Fin d) : |x i| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i

end RitzPk.Obstacle
