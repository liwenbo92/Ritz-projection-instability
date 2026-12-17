import RitzPk.Completion.Geometry.SuppliedFamilyPlacedBoundary
import RitzPk.Completion.Geometry.SuppliedFamilyContractedHost
import RitzPk.Completion.Geometry.HostLowShellAffineBounds

/-!
# Exact return of a constructed normalized host

These adapters use the literal normalizedCell produced from the chosen
old cell, its actual positive diameter, and the one fixed reference
equivalence. They derive all lower placement hypotheses from that exact
identity. No extra physical-affine Ritz covariance, new mesh family,
ordering of old vertices, or new interior-map premise is introduced.

The fixed reference equivalence supplies a uniform true reference
minimum and shape bound. Its affine action is confined to reference
coordinates; physical placement remains translation and scalar dilation.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.SuppliedFamily
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar Set Metric
open scoped Classical ENNReal

variable {d : ℕ} {Ω Q : TopologicalSpace.Opens (E d)}
  {B : BoundaryFittedMesh Q} {L : ℝ}

theorem normalizedCell_reference_return (T : MappedCell d)
    (q : AffineBasis (Fin (d+1)) ℝ (E d)) (c : E d)
    {r : ℝ} (hr : 0<r) :
    referenceChange q '' (normalizedCell T q c r hr).refCell=T.refCell := by
  change referenceChange q '' ((referenceChange q).symm '' T.refCell)=T.refCell
  rw [image_image]
  simp only [AffineEquiv.apply_symm_apply,image_id']

theorem signedHost_reference_hull (H : SignedHostClass Q B L)
    (q : AffineBasis (Fin (d+1)) ℝ (E d))
    (hQ : (Q:Set (E d))=interior (affineBasisHull q)) :
    H.host.chart.refCell=affineBasisHull q := by
  rw [H.host.refEq,H.sameReference]
  exact referenceDomain_closure q Q hQ

theorem signedHost_inverseInterior (H : SignedHostClass Q B L) :
    MapsTo H.host.chart.inverse (interior H.host.chart.cell) (interior H.host.chart.refCell) := by
  rw [← H.physicalInterior,← H.referenceInterior]
  exact H.mapsInverseInterior

theorem referenceChange_lipschitz_pair
    (q : AffineBasis (Fin (d+1)) ℝ (E d)) {C : ℝ} (hC : 0<C)
    (hb : ∀ x y : E d,
      dist x y/C≤dist (referenceChange q x) (referenceChange q y) ∧
      dist (referenceChange q x) (referenceChange q y)≤C*dist x y) :
    LipschitzWith ⟨C,hC.le⟩ (referenceChange q) ∧
      LipschitzWith ⟨C,hC.le⟩ (referenceChange q).symm := by
  constructor
  · exact LipschitzWith.of_dist_le_mul (fun x y => (hb x y).2)
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := (hb ((referenceChange q).symm x) ((referenceChange q).symm y)).1
    rw [AffineEquiv.apply_symm_apply,AffineEquiv.apply_symm_apply] at h
    change dist ((referenceChange q).symm x) ((referenceChange q).symm y) ≤ C * dist x y
    rw [mul_comm]
    exact (div_le_iff₀ hC).mp h

section Actual
variable (hd : 2≤d) (R : FixedRealization Ω) (host : Fin R.mesh.n)
  (q : AffineBasis (Fin (d+1)) ℝ (E d))
  (hQ : (Q:Set (E d))=interior (affineBasisHull q))
  (H : SignedHostClass Q B L) (center : E d)
  (hchart : H.host.chart=normalizedCell (R.mesh.T host) q center
    (diam (R.mesh.T host).cell) (FixedChart.cell_diameter_pos (by omega) R.mesh host))
  (hphysical : similarityMap (LinearIsometryEquiv.refl ℝ (E d)) center
    (diam (R.mesh.T host).cell) '' (H.host.U:Set (E d))=interior (R.mesh.T host).cell)

include hd hchart in
theorem actual_reference_return :
    referenceChange q '' H.host.chart.refCell=(R.mesh.T host).refCell := by
  rw [hchart]
  exact normalizedCell_reference_return _ _ _ _

include hd hchart in
theorem actual_forward_return (ξ : E d) (_hξ : ξ∈H.host.chart.refCell) :
    (R.mesh.T host).forward (referenceChange q ξ)=
      SuppliedSimilarity.map center (diam (R.mesh.T host).cell) (H.host.chart.forward ξ) := by
  rw [hchart]
  exact (normalizedCell_recover_forward _ _ _ _ _ ξ).symm

include hd hchart hphysical in
theorem actual_original_interior :
    (R.mesh.T host).forward '' interior (R.mesh.T host).refCell=
      interior (R.mesh.T host).cell :=
  placedHost_originalInterior (R:=R) (host:=host) (H:=H.host)
    (hU:=H.physicalInterior) (hF:=signedHost_forwardInterior H)
    (e:=referenceChange q) (href:=actual_reference_return hd R host q H center hchart)
    (c:=center) (hchart:=actual_forward_return hd R host q H center hchart)
    (hphysical:=hphysical) (signedHost_inverseInterior H)

def actualReturnedMesh (F : BoundaryFittedMesh H.host.refDomain) :
    BoundaryFittedMesh (FixedHost.referenceOpen R.mesh host) :=
  returnedReferenceMesh R host H.host (signedHost_referenceInterior H) (referenceChange q)
    (actual_reference_return hd R host q H center hchart) F

include hQ in
theorem actualReturnedMesh_boundary (F : BoundaryFittedMesh H.host.refDomain)
    (hb : simplexBoundaryComplex q≤F.complex) :
    simplexBoundaryComplex (FixedChart.referenceBasis R.mesh host)≤
      (actualReturnedMesh hd R host q H center hchart F).complex :=
  returnedReference_boundary R host H.host (signedHost_referenceInterior H) q
    (signedHost_reference_hull H q hQ) (referenceChange q)
    (actual_reference_return hd R host q H center hchart) F hb

theorem actualReturnedMesh_bounds (F : BoundaryFittedMesh H.host.refDomain)
    {C κ : ℝ} (hC : 0<C)
    (hb : ∀ x y : E d,
      dist x y/C≤dist (referenceChange q x) (referenceChange q y) ∧
      dist (referenceChange q x) (referenceChange q y)≤C*dist x y)
    (hshape : F.ShapeBound κ) :
    F.minDiameter/C≤(actualReturnedMesh hd R host q H center hchart F).minDiameter ∧
      (actualReturnedMesh hd R host q H center hchart F).ShapeBound (C^2*κ) := by
  letI : NeZero d := ⟨by omega⟩
  obtain ⟨hf,hi⟩ := referenceChange_lipschitz_pair q hC hb
  exact Host.lowShell_affineMesh_minimum_shape F
    (Host.normalized_reference_nonempty H.host (signedHost_referenceInterior H))
    (referenceChange q) hC hf hi hshape

def normalizedPlacedCertificate (F : BoundaryFittedMesh H.host.refDomain)
    (k : ℕ) {K : Set (E d)} {s C : ℝ} (hC : 0≤C)
    (P : SignedStageCertificate
      ((Host.subdivisionMesh H.host F (signedHost_referenceInterior H)
        H.physicalInterior (signedHost_forwardInterior H)).pkStage k) K s C)
    (hreact : ∀ v : FreeMappedProbe
        (Host.subdivisionMesh H.host F (signedHost_referenceInterior H)
          H.physicalInterior (signedHost_forwardInterior H)) (fun _=>k),
      freeMappedSup v≠⊤ → |freeMappedPair v (P.dual.val:H01 H.host.U)|≤C*(freeMappedSup v).toReal) :
    SignedStageCertificate
      ((FixedHost.mesh R host (actualReturnedMesh hd R host q H center hchart F)).pkStage k)
      (SuppliedSimilarity.map center (diam (R.mesh.T host).cell) '' K) s C :=
  actualPlacedCertificate R host H.host (signedHost_referenceInterior H) H.physicalInterior
    (signedHost_forwardInterior H) F (referenceChange q)
    (actual_reference_return hd R host q H center hchart) center
    (FixedChart.cell_diameter_pos (by omega) R.mesh host)
    (actual_forward_return hd R host q H center hchart) hphysical
    (actual_original_interior hd R host q H center hchart hphysical) hd k hC P hreact

end Actual
end RitzPk.Completion.Geometry.SuppliedFamily
