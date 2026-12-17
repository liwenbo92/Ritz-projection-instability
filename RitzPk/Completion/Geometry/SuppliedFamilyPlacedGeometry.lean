import RitzPk.Completion.Geometry.SuppliedSimilarityCertificate
import RitzPk.Completion.Geometry.SuppliedFamilyNormalizedHost
import RitzPk.Completion.Geometry.FixedHostReplacementGeometry
import RitzPk.Completion.Geometry.HostAffineMesh
import RitzPk.Completion.Geometry.HostSubdivision

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.SuppliedFamily
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory
open scoped Classical ENNReal

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

section Reference
variable (R : FixedRealization Ω) (host : Fin R.mesh.n)
  (H : NormalizedHost d)
  (hQ : (H.refDomain:Set (E d))=interior H.chart.refCell)
  (e : E d≃ᵃ[ℝ]E d)
  (href : e '' H.chart.refCell=(R.mesh.T host).refCell)

include hQ href in
theorem returnedReference_domain :
    e '' (H.refDomain:Set (E d))=
      (FixedHost.referenceOpen R.mesh host:Set (E d)) := by
  erw [hQ,e.toHomeomorphOfFiniteDimensional.image_interior,href] <;> rfl

def returnedReferenceMesh (F : BoundaryFittedMesh H.refDomain) :
    BoundaryFittedMesh (FixedHost.referenceOpen R.mesh host) :=
  Host.referenceAffineMeshOn e F (returnedReference_domain R host H hQ e href)

end Reference

section Geometry
variable (R : FixedRealization Ω) (host : Fin R.mesh.n)
  (H : NormalizedHost d)
  (hQ : (H.refDomain:Set (E d))=interior H.chart.refCell)
  (hU : (H.U:Set (E d))=interior H.chart.cell)
  (hF : MapsTo H.chart.forward (interior H.chart.refCell) (interior H.chart.cell))
  (F : BoundaryFittedMesh H.refDomain)
  (e : E d≃ᵃ[ℝ]E d)
  (href : e '' H.chart.refCell=(R.mesh.T host).refCell)
  (c : E d) {r : ℝ} (hr : 0<r)
  (hchart : ∀ ξ∈H.chart.refCell,
    (R.mesh.T host).forward (e ξ)=SuppliedSimilarity.map c r (H.chart.forward ξ))
  (hphysical : SuppliedSimilarity.map c r '' (H.U:Set (E d))=
    interior (R.mesh.T host).cell)
  (holdInterior : (R.mesh.T host).forward '' interior (R.mesh.T host).refCell=
    interior (R.mesh.T host).cell)

abbrev placedMesh : MappedMesh Ω :=
  FixedHost.mesh R host (returnedReferenceMesh R host H hQ e href F)

def placedCoreIndex (j : Fin (Host.subdivisionMesh H F hQ hU hF).n) :
    Fin (placedMesh R host H hQ F e href).n :=
  FixedHost.insertedIndex R host (returnedReferenceMesh R host H hQ e href F)
    (Host.referenceAffineTopCell e F (Host.subdivisionEnumeration F j))

theorem placedCore_reference (j : Fin (Host.subdivisionMesh H F hQ hU hF).n) :
    BijOn e ((Host.subdivisionMesh H F hQ hU hF).T j).refCell
      ((placedMesh R host H hQ F e href).T
        (placedCoreIndex R host H hQ hU hF F e href j)).refCell := by
  rw [placedCoreIndex,FixedHost.inserted_cell]
  change BijOn e (simplicialTopCellHull F.complex (Host.subdivisionEnumeration F j))
    (simplicialTopCellHull (Host.referenceAffineMesh e F).complex
      (Host.referenceAffineTopCell e F (Host.subdivisionEnumeration F j)))
  rw [Host.referenceAffineTopCell_hull]
  exact ⟨fun x hx => ⟨x,hx,rfl⟩,e.injective.injOn,by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨x,hx,rfl⟩⟩

include hchart in
theorem placedCore_forward (j : Fin (Host.subdivisionMesh H F hQ hU hF).n)
    (ξ : E d) (hξ : ξ∈((Host.subdivisionMesh H F hQ hU hF).T j).refCell) :
    ((placedMesh R host H hQ F e href).T
        (placedCoreIndex R host H hQ hU hF F e href j)).forward (e ξ)=
      SuppliedSimilarity.map c r (((Host.subdivisionMesh H F hQ hU hF).T j).forward ξ) := by
  rw [placedCoreIndex,FixedHost.inserted_cell]
  exact hchart ξ (Host.subdivisionCarrier_subset H F _ hξ)

include hphysical in
theorem placedHost_inside : SuppliedSimilarity.imageOpen c hr H.U≤Ω := by
  change SuppliedSimilarity.map c r '' (H.U:Set (E d))⊆(Ω:Set (E d))
  rw [hphysical]
  exact R.mesh.interiorsFit host

include hU hF href hchart hphysical in
/-- The old host interior identity is recovered from the two actual
normalized interior maps. A later adapter therefore need not assume a
new interior-surjectivity property of an arbitrary mapped cell. -/
theorem placedHost_originalInterior
    (hG : MapsTo H.chart.inverse (interior H.chart.cell) (interior H.chart.refCell)) :
    (R.mesh.T host).forward '' interior (R.mesh.T host).refCell=
      interior (R.mesh.T host).cell := by
  have hi : e '' interior H.chart.refCell=interior (R.mesh.T host).refCell := by
    erw [e.toHomeomorphOfFiniteDimensional.image_interior,href] <;> rfl
  ext x
  constructor
  · rintro ⟨ξ,hξ,rfl⟩
    obtain ⟨η,hη,rfl⟩ := hi.symm ▸ hξ
    rw [hchart η (interior_subset hη)]
    apply hphysical ▸ Set.mem_image_of_mem (SuppliedSimilarity.map c r) ?_
    rw [hU]
    exact hF hη
  · intro hx
    obtain ⟨y,hy,rfl⟩ := hphysical.symm ▸ hx
    have hyint : y∈interior H.chart.cell := hU ▸ hy
    have hη := hG hyint
    refine ⟨e (H.chart.inverse y),hi ▸ ⟨_,hη,rfl⟩,?_⟩
    rw [hchart _ (interior_subset hη),H.chart.rightInverse (interior_subset hyint)]

include hphysical holdInterior in
/-- This dichotomy classifies every cell of the actual returned mesh.
No physical cell is silently discarded at the localization boundary. -/
theorem placedCore_or_exterior (i : Fin (placedMesh R host H hQ F e href).n) :
    (∃ j,placedCoreIndex R host H hQ hU hF F e href j=i) ∨
      Disjoint ((placedMesh R host H hQ F e href).T i).cell
        (SuppliedSimilarity.imageOpen c hr H.U:Set (E d)) := by
  rcases FixedHost.index_cases R host (returnedReferenceMesh R host H hQ e href F) i with
    ⟨a,ha,rfl⟩ | ⟨s,rfl⟩
  · right
    rw [FixedHost.exterior_cell]
    apply Set.disjoint_left.mpr
    intro x hx hxhost
    have hxinterior : x∈interior (R.mesh.T host).cell := hphysical ▸ hxhost
    obtain ⟨ξ,hξ,rfl⟩ := holdInterior.symm ▸ hxinterior
    exact FixedChart.referenceInterior_misses_other R.mesh R.faceToFace host a ha.symm hξ hx
  · left
    obtain ⟨t,ht⟩ := (Host.referenceAffineTopCell_bijective e F).2 s
    refine ⟨(Host.subdivisionEnumeration F).symm t,?_⟩
    simp only [placedCoreIndex,Equiv.apply_symm_apply,ht]

section Certificate
variable (hd : 2≤d) (k : ℕ) {K : Set (E d)} {s C : ℝ} (hC : 0≤C)
  (P : SignedStageCertificate ((Host.subdivisionMesh H F hQ hU hF).pkStage k) K s C)
  (hreact : ∀ v : FreeMappedProbe (Host.subdivisionMesh H F hQ hU hF) (fun _=>k),
    freeMappedSup v≠⊤ → |freeMappedPair v (P.dual.val:H01 H.U)|≤C*(freeMappedSup v).toReal)

def actualPlacedCertificate : SignedStageCertificate
    ((placedMesh R host H hQ F e href).pkStage k) (SuppliedSimilarity.map c r '' K) s C :=
  SuppliedSimilarity.placedCertificate hd c hr
    (placedHost_inside R host H c hr hphysical)
    (Host.subdivisionMesh H F hQ hU hF) (placedMesh R host H hQ F e href)
    (placedCoreIndex R host H hQ hU hF F e href) (fun _=>e)
    (placedCore_reference R host H hQ hU hF F e href)
    (placedCore_forward R host H hQ hU hF F e href c hchart)
    (placedCore_or_exterior R host H hQ hU hF F e href c hr hphysical holdInterior)
    k hC P hreact

theorem actualPlacedCertificate_energy :
    ‖H01_gradient Ω (H01_test Ω
      (actualPlacedCertificate R host H hQ hU hF F e href c hr hchart hphysical
        holdInterior hd k hC P hreact).input)‖^2=
      r^(d-2)*‖H01_gradient H.U (H01_test H.U P.input)‖^2 :=
  SuppliedSimilarity.placedCertificate_source_energy hd c hr
    (placedHost_inside R host H c hr hphysical)
    (Host.subdivisionMesh H F hQ hU hF) (placedMesh R host H hQ F e href)
    (placedCoreIndex R host H hQ hU hF F e href) (fun _=>e)
    (placedCore_reference R host H hQ hU hF F e href)
    (placedCore_forward R host H hQ hU hF F e href c hchart)
    (placedCore_or_exterior R host H hQ hU hF F e href c hr hphysical holdInterior)
    k hC P hreact

end Certificate
end Geometry

end RitzPk.Completion.Geometry.SuppliedFamily
