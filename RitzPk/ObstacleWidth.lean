import RitzPk.ResolvedDomainTable

noncomputable section
set_option autoImplicit false

namespace RitzPk.Obstacle
open Set Metric RitzMain.Analysis.Sobolev RitzMain.Geometry ResolvedDomain
open scoped Classical Topology

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}

theorem coord_dist (x y : E d) (i : Fin d) : |x i - y i| ≤ dist x y := by
  simpa [Real.norm_eq_abs, dist_eq_norm] using PiLp.norm_apply_le (x-y) i

end RitzPk.Obstacle
