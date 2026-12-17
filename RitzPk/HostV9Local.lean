import RitzPk.HostV9Children
import RitzPk.HostV9Placement
import RitzPk.HostV9Transfer
noncomputable section
set_option autoImplicit false
namespace RitzPk.Resolution.V09
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open Completion Completion.Public Completion.Geometry Completion.Geometry.SuppliedFamily
open Completion.Geometry.SuppliedNormalized Set MeasureTheory Metric
open scoped Classical ENNReal Distributions Topology NNReal
variable {d k : ℕ} {Q D : TopologicalSpace.Opens (E d)}

open FixedHostNormalized
structure LocalResult (R : FixedRealization D) (i : Fin R.mesh.n) (k : ℕ)
    (h s c C κ L' : ℝ) where
  changeHost : OneHostReplacement R.mesh
  selected : changeHost.host = i
  children : Children R i changeHost κ L'
  certificate : SignedStageCertificate (changeHost.mesh.pkStage k) (R.mesh.T i).cell (s/4) C
  support : tsupport (certificate.input : E d → ℝ) ⊆ (region R i : Set (E d))
  positive : ∀ x, 0 ≤ certificate.input x
  compactDual : Tight (region R i) (certificate.dual.val : H01 D)
  reaction : Reaction (region R i) changeHost.mesh (fun j => changeHost.parent j = i)
    k (certificate.dual.val : H01 D) C
  minimum : min R.mesh.minDiameter (c * diam (R.mesh.T i).cell * (h^3/s)) ≤
    changeHost.mesh.minDiameter
  energy : ‖H01_gradient D (H01_test D certificate.input)‖^2 ≤
    (diam (R.mesh.T i).cell)^(d-2) * (C*s/h)^2

end RitzPk.Resolution.V09
