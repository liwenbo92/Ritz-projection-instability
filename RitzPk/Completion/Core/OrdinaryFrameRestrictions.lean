import RitzPk.Geometry.StationaryFrameRestriction
import Mathlib.Analysis.Normed.Operator.Basic
import RitzPk.Completion.Core.FiniteRealStability
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Basis.VectorSpace
import RitzPk.Certificates.WordFieldPairing

noncomputable section
set_option autoImplicit false

namespace RitzPk
open RitzMain.Analysis.Sobolev Set MeasureTheory
open scoped BigOperators Distributions

namespace PhysicalFrameGeometry
variable {d : ℕ} (G : PhysicalFrameGeometry d) (g : G.TraceGeometry)
  (k : ℕ) (hk : 0 < k)
  (hconn : ∀ i j : G.CapCell, Relation.ReflTransGen
    (fun i j => ∃ x, x ∈ G.capCells i ∧ x ∈ G.capCells j) i j)

/-- The genuine frame lift when n frame levels remain. The n=0
convention agrees with the original ordinary-tail interface. -/
def ordinaryFrameLift (n : ℕ) : G.Trace g k →ₗ[ℝ] G.Gauge g k :=
  let F := G.meshResponseFrame g k hk
  let A := F.responseIter (G.ordinaryCapResponse g k hk hconn)
    (G.capResponse_psd g k hk G.capCells_compact G.capCells_interior_nonempty hconn) (n-1)
  F.lift A.val A.property

end PhysicalFrameGeometry
end RitzPk
