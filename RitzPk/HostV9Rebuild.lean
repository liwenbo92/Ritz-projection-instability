import RitzPk.HostV9Local
noncomputable section
set_option autoImplicit false
namespace RitzPk.Resolution.V09
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open Completion Completion.Public Completion.Geometry Completion.Geometry.SuppliedFamily
open Completion.Geometry.SuppliedNormalized Set MeasureTheory Metric
open scoped Classical ENNReal Distributions Topology NNReal
variable {d k : ℕ} {Q D : TopologicalSpace.Opens (E d)}

open FixedHostNormalized

theorem rebuild {R : FixedRealization D} {i : Fin R.mesh.n} {h s c C κ L' : ℝ}
    (Y : OneHostReplacement R.mesh) (hy : Y.host = i)
    (hchild : Children R i Y κ L')
    {M : MappedMesh D}
    (heq : (Y.mesh.pkStage k).V = (M.pkStage k).V)
    (Z : SignedStageCertificate (M.pkStage k) (R.mesh.T i).cell (s/4) C)
    (hs : tsupport (Z.input : E d → ℝ) ⊆ (region R i : Set (E d)))
    (hp : ∀ x, 0 ≤ Z.input x)
    (ht : Tight (region R i) (Z.dual.val : H01 D))
    (hr : Reaction (region R i) Y.mesh (fun j => Y.parent j = i) k (Z.dual.val : H01 D) C)
    (hm : min R.mesh.minDiameter (c * diam (R.mesh.T i).cell * (h^3/s)) ≤ Y.mesh.minDiameter)
    (he : ‖H01_gradient D (H01_test D Z.input)‖^2 ≤
      (diam (R.mesh.T i).cell)^(d-2) * (C*s/h)^2) :
    Nonempty (LocalResult R i k h s c C κ L') := by
  exact ⟨Y,hy,hchild,SignedStageCertificate.transferCertificate heq Z,hs,hp,ht,hr,hm,he⟩

end RitzPk.Resolution.V09
