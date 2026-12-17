import RitzPk.Completion.Geometry.SuppliedFamilyContractedHost
import RitzPk.Completion.Geometry.SuppliedFamilyTransitionGeometry
import RitzPk.Completion.Geometry.HostPaddingMesh
import RitzPk.Completion.Core.SignedCertificates

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.SuppliedFamily
open RitzMain.Geometry.Collar (simplexBoundaryComplex)
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory
open scoped Classical ENNReal Distributions

variable {d : ℕ}
local instance (priority := high) decEqSuppliedTransition : DecidableEq (E d) := fun a b => Classical.propDecidable (a = b)

/-- Actual full-stage certificate on an actual filling. The subordinate
core inclusion and exterior dichotomy are supplied by the constructed
two-template collar in the theorem below. -/
theorem transition_certificate_from_core (H : NormalizedHost d)
    (hQ : (H.refDomain:Set (E d))=interior H.chart.refCell)
    (hU : (H.U:Set (E d))=interior H.chart.cell)
    (hF : MapsTo H.chart.forward (interior H.chart.refCell) (interior H.chart.cell))
    (p : E d) (hp : p∈interior H.chart.refCell)
    (δ : ℝ) (hδ : 0<δ) (hδ1 : δ<1)
    (k : ℕ) (h s c C κR κP : ℝ) (hC : 0≤C)
    (P : HostCompletion (Host.contractedHost H hQ hF p hp δ hδ hδ1) k h s c C κR κP)
    (F : BoundaryFittedMesh H.refDomain)
    (hcore : ∀ t∈P.sub.refMesh.complex.faces,
      t.image (Host.innerHomothety p δ hδ).toAffineMap∈F.complex.faces)
    (hexterior : ∀ t∈F.complex.faces,
      (∃ u∈P.sub.refMesh.complex.faces,t=u.image (Host.innerHomothety p δ hδ).toAffineMap) ∨
        Disjoint (convexHull ℝ (t:Set (E d)))
          (Host.innerHomothety p δ hδ '' (H.refDomain:Set (E d)))) :
    ∃ Z : SignedStageCertificate ((Host.subdivisionMesh H F hQ hU hF).pkStage k)
        (Host.contractedHost H hQ hF p hp δ hδ hδ1).chart.cell (s/2) C,
      Z.input=affineExtendTest (Host.paddingCore_inside H hQ hU hF p hp δ hδ hδ1) P.w ∧
      (Z.dual.val:H01 H.U)=H01_inclusion (Host.paddingCore_inside H hQ hU hF p hp δ hδ hδ1)
        (P.z.val:H01 (Host.contractedHost H hQ hF p hp δ hδ hδ1).U) ∧
      ‖H01_gradient H.U (H01_test H.U Z.input)‖≤C*s/h ∧
      ∀ v : FreeMappedProbe (Host.subdivisionMesh H F hQ hU hF) (fun _=>k),
        freeMappedSup v≠⊤ → |freeMappedPair v (Z.dual.val:H01 H.U)|≤C*(freeMappedSup v).toReal := by
  let Hc := Host.contractedHost H hQ hF p hp δ hδ hδ1
  let hDU : Hc.U≤H.U := Host.paddingCore_inside H hQ hU hF p hp δ hδ hδ1
  let M := Host.subdivisionMesh H F hQ hU hF
  let w := affineExtendTest hDU P.w
  let z : (M.pkStage k).V := ⟨H01_inclusion hDU (P.z.val:H01 Hc.U),
    Host.paddingCore_dual_mem H hQ hU hF p hp δ hδ hδ1 P.sub F hcore hexterior k P.z⟩
  have hreact : ∀ v : FreeMappedProbe M (fun _=>k), freeMappedSup v≠⊤ →
      |freeMappedPair v (z.val:H01 H.U)|≤C*(freeMappedSup v).toReal :=
    Host.paddingCore_reaction H hQ hU hF p hp δ hδ hδ1 P.sub F hcore
      k (P.z.val:H01 Hc.U) hC P.reaction
  let Z : SignedStageCertificate (M.pkStage k) Hc.chart.cell (s/2) C := {
    input := w
    support := by
      intro x hx
      rw [Hc.physEq]
      exact subset_closure (P.w.tsupport_subset hx)
    unit := (affineExtendTest_eLpNorm hDU P.w ∞).trans P.unit
    dual := z
    signal_bound := by
      have hs : s/2≤H01_dirichlet H.U (H01_test H.U w) z.val := by
        change s/2≤H01_dirichlet H.U (H01_test H.U (affineExtendTest hDU P.w))
          (H01_inclusion hDU (P.z.val:H01 Hc.U))
        rw [affineExtendTest_H01]
        simpa only [H01_dirichlet,H01_inclusion_gradient] using! P.signal
      exact hs.trans (le_abs_self _)
    allProbe := by
      obtain ⟨free⟩ := mappedTrial_freeRepresentation M k
      intro v
      have hfinite : freeMappedSup (free.probe v)≠⊤ := by
        rw [free.sup_eq]
        exact (M.pkStage k).supFinite v
      have hb := hreact (free.probe v) hfinite
      rw [free.pair_eq,free.sup_eq] at hb
      exact hb }
  refine ⟨Z,rfl,rfl,?_,hreact⟩
  change ‖H01_gradient H.U (H01_test H.U (affineExtendTest hDU P.w))‖≤C*s/h
  rw [affineExtendTest_gradient]
  exact P.sourceEnergy

/-- The collar and its constants precede ALL later normalized charts,
canonical signals, degrees and actual H10 completions. B is the genuine
inner template; the final filling contains whole outer simplex facets.
No final mesh/certificate or trace equality is assumed as an extra input. -/
theorem uniform_unsplit_transition_certificates
    (hd : 0<d) (Q : TopologicalSpace.Opens (E d))
    (q : AffineBasis (Fin (d+1)) ℝ (E d)) (B : BoundaryFittedMesh Q)
    (hQ : (Q:Set (E d))=interior (affineBasisHull q))
    (p : E d) (hp : p∈(Q:Set (E d)))
    (δ : ℝ) (hδ : 0<δ) (hδ1 : δ<1) :
    ∃ a κC : ℝ, 0<a ∧ 0<κC ∧
      ∀ (L : ℝ) (H : SignedHostClass Q B L)
        (k : ℕ) (h s c C κR κP : ℝ), 0≤C →
      ∀ P : HostCompletion (contractedSignedHost H p hp δ hδ hδ1).host k h s c C κR κP,
      ∃ F : BoundaryFittedMesh H.host.refDomain,
        let M := Host.subdivisionMesh H.host F (signedHost_referenceInterior H)
          H.physicalInterior (signedHost_forwardInterior H)
        simplexBoundaryComplex q≤F.complex ∧
        min (δ*P.sub.refMesh.minDiameter) a≤F.minDiameter ∧
        F.ShapeBound (max κR κC) ∧ M.ShapeBound (2*L^2*(max κR κC)) ∧
        ∃ Z : SignedStageCertificate (M.pkStage k)
            (contractedSignedHost H p hp δ hδ hδ1).host.chart.cell (s/2) C,
          Z.input=affineExtendTest (contractedSignedHost_domain_le H p hp δ hδ hδ1) P.w ∧
          (Z.dual.val:H01 H.host.U)=H01_inclusion (contractedSignedHost_domain_le H p hp δ hδ hδ1)
            (P.z.val:H01 (contractedSignedHost H p hp δ hδ hδ1).host.U) ∧
          ‖H01_gradient H.host.U (H01_test H.host.U Z.input)‖≤C*s/h ∧
          ∀ v : FreeMappedProbe M (fun _=>k), freeMappedSup v≠⊤ →
            |freeMappedPair v (Z.dual.val:H01 H.host.U)|≤C*(freeMappedSup v).toReal := by
  obtain ⟨a,κC,ha,hκC,hfill⟩ := unsplit_reference_padding_exists hd q B hQ p hp hδ hδ1
  refine ⟨a,κC,ha,hκC,?_⟩
  intro L H k h s c C κR κP hC P
  rcases H with ⟨H,hRef,hMesh,hQH,hUH,hFH,hGH,hHL⟩
  cases hRef
  have hMeshEq : H.referenceMesh=B := eq_of_heq hMesh
  have hF : MapsTo H.chart.forward (interior H.chart.refCell) (interior H.chart.cell) := by
    rw [← hQH,← hUH]
    exact hFH
  have hG : MapsTo H.chart.inverse (interior H.chart.cell) (interior H.chart.refCell) := by
    rw [← hUH,← hQH]
    exact hGH
  have hpH : p∈interior H.chart.refCell := hQH ▸ hp
  have htrace : traceFaceSets P.sub.refMesh (frontier (H.refDomain:Set (E d)))=
      traceFaceSets B (frontier (H.refDomain:Set (E d))) := by
    have hs := P.sub.boundarySame
    change traceFaceSets P.sub.refMesh (frontier (H.refDomain:Set (E d)))=
      traceFaceSets H.referenceMesh (frontier (H.refDomain:Set (E d))) at hs
    simpa only [hMeshEq] using hs
  obtain ⟨F,hboundary,hcore,hexterior,hgeometry⟩ := hfill P.sub.refMesh htrace
  have hgeometry' := hgeometry κR P.shapeRef
  refine ⟨F,hboundary,hgeometry'.1,hgeometry'.2,?_,?_⟩
  · have hb := Host.subdivision_shape H F hQH hUH hF hG hd hgeometry'.2
    have hL : 0<L := H.Lpos.trans_le hHL
    have hsquare : H.L^2≤L^2 := (sq_le_sq₀ H.Lpos.le hL.le).mpr hHL
    have hκ : 0≤max κR κC := hκC.le.trans (le_max_right _ _)
    intro i
    refine ⟨(hb i).1,(hb i).2.trans ?_⟩
    nlinarith [mul_le_mul_of_nonneg_right hsquare hκ]
  · exact transition_certificate_from_core H hQH hUH hF p hpH δ hδ hδ1
      k h s c C κR κP hC P F hcore hexterior

end RitzPk.Completion.Geometry.SuppliedFamily
