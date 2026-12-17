import RitzPk.HostV9Rebuild
noncomputable section
set_option autoImplicit false
namespace RitzPk.Resolution.V09
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open Completion Completion.Public Completion.Geometry Completion.Geometry.SuppliedFamily
open Completion.Geometry.SuppliedNormalized Set MeasureTheory Metric
open scoped Classical ENNReal Distributions Topology NNReal
variable {d k : ℕ} {Q D : TopologicalSpace.Opens (E d)}

open FixedHostNormalized

theorem assemble (hd : 2 ≤ d) (R : FixedRealization D) (i : Fin R.mesh.n)
    (N : BoundaryFittedMesh (FixedHost.referenceOpen R.mesh i))
    (hb : simplexBoundaryComplex (FixedChart.referenceBasis R.mesh i) ≤ N.complex)
    {h s c C κ L' : ℝ}
    (hchild : Children R i (replacement R i N hd hb) κ L')
    (Z : SignedStageCertificate ((FixedHost.mesh R i N).pkStage k) (R.mesh.T i).cell (s/4) C)
    (hs : tsupport (Z.input : E d → ℝ) ⊆ (region R i : Set (E d)))
    (hp : ∀ x, 0 ≤ Z.input x)
    (ht : Tight (region R i) (Z.dual.val : H01 D))
    (hr : Reaction (region R i) (mesh R i N) (fun j => FixedHost.parent R i N j = i)
      k (Z.dual.val : H01 D) C)
    (hm : min R.mesh.minDiameter (c * diam (R.mesh.T i).cell * (h^3/s)) ≤
      (FixedHost.mesh R i N).minDiameter)
    (he : ‖H01_gradient D (H01_test D Z.input)‖^2 ≤
      (diam (R.mesh.T i).cell)^(d-2) * (C*s/h)^2) :
    Nonempty (LocalResult R i k h s c C κ L') := by
  exact rebuild (M := FixedHost.mesh R i N) (k := k) (h := h) (s := s) (c := c)
    (replacement R i N hd hb) rfl hchild (fullSpace_eq R i N k) Z hs hp ht hr
    (hm.trans (extrema R i N).1.ge) he

end RitzPk.Resolution.V09
