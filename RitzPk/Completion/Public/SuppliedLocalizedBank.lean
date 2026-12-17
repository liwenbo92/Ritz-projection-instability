import RitzPk.Completion.Public.SuppliedLocalizedHosts
import RitzPk.Completion.Public.SuppliedNormalizedBank
import RitzPk.Completion.Geometry.FixedHostReplacementGeometry

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Public.SuppliedLocalized
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar Set Filter
open scoped Topology Distributions ENNReal

variable {d q k : ℕ} {Ω O : TopologicalSpace.Opens (E d)}

def realization (B : SuppliedMappedFamily Ω) (P : ControlledPolynomialSupply O B q)
    (m : ℕ) : FixedRealization (B.domain m) where
  mesh := B.mesh m
  faceToFace := B.faceToFace m
  compatible := (P.compatible m).1
  boundaryFitted := (P.compatible m).2
  chartBound i := Classical.choose (B.individuallyBiLipschitz m i)
  chartBiLipschitz i := Classical.choose_spec (B.individuallyBiLipschitz m i)

structure Insertion (B : SuppliedMappedFamily Ω) (P : ControlledPolynomialSupply O B q)
    (H : HostSelection O B) (k : ℕ) (hd : 2≤d)
    (C : SuppliedNormalized.InsertionConstants) (κref : ℝ) (m n : ℕ) where
  referenceFilling : BoundaryFittedMesh (Geometry.FixedHost.referenceOpen (B.mesh m) (H.host m))
  wholeBoundary : simplexBoundaryComplex (Geometry.FixedChart.referenceBasis (B.mesh m) (H.host m))≤
    referenceFilling.complex
  referenceShape : referenceFilling.ShapeBound κref
  replacement : OneHostReplacement (B.mesh m)
  replacement_eq : replacement=Geometry.FixedHost.oneHostReplacement
    (realization B P m) (H.host m) referenceFilling hd wholeBoundary
  host_eq : replacement.host=H.host m
  certificate : SignedStageCertificate (replacement.mesh.pkStage k) H.compact
    (C.signal*C.gamma^n) C.reaction
  positive : ∀x,0≤certificate.input x
  shape : replacement.mesh.ShapeBound C.shape
  minimum : min (B.mesh m).minDiameter
    (C.alpha*hostSize B H m*C.rho^n)≤replacement.mesh.minDiameter
  energy : ‖H01_gradient (B.domain m) (H01_test (B.domain m) certificate.input)‖^2≤
    (hostSize B H m)^(d-2)*(C.energy*C.normBase^n)^2

structure InsertionBank (B : SuppliedMappedFamily Ω) (P : ControlledPolynomialSupply O B q)
    (H : HostSelection O B) (k : ℕ) (hd : 2≤d) where
  constants : SuppliedNormalized.InsertionConstants
  referenceShape : ℝ
  referenceShape_pos : 0<referenceShape
  onset : ℕ
  supportInside : ∀m,onset≤ m → H.compact⊆(B.domain m:Set (E d))
  hostInside : ∀m,onset≤ m → ((B.mesh m).T (H.host m)).cell⊆H.compact
  insert : ∀m,onset≤ m → ∀n,Insertion B P H k hd constants referenceShape m n

end RitzPk.Completion.Public.SuppliedLocalized
