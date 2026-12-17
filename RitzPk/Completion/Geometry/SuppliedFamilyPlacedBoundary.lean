import RitzPk.Completion.Geometry.SuppliedFamilyPlacedGeometry
import RitzPk.Completion.Geometry.SuppliedFamilyBoundary
import RitzPk.Completion.Geometry.SuppliedFamilyTransitionGeometry

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.SuppliedFamily
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar Set
open RitzMain.Geometry.OrderedRefinement
open scoped Classical

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}
local instance (priority := high) decEqPlacedBoundary : DecidableEq (E d) := fun a b => Classical.propDecidable (a=b)

section Boundary
variable (R : FixedRealization Ω) (host : Fin R.mesh.n)
  (H : NormalizedHost d)
  (hQ : (H.refDomain:Set (E d))=interior H.chart.refCell)
  (q : AffineBasis (Fin (d+1)) ℝ (E d))
  (hHull : H.chart.refCell=affineBasisHull q)
  (e : E d≃ᵃ[ℝ]E d)
  (href : e '' H.chart.refCell=(R.mesh.T host).refCell)

include H hQ hHull href

/-- Equal actual simplex hulls identify the vertices without claiming
that the two independently chosen affine bases have the same ordering. -/
theorem returnedReference_vertices :
    (basisCellVertices q).image e.toAffineMap=
      basisCellVertices (FixedChart.referenceBasis R.mesh host) := by
  have hQq : (H.refDomain:Set (E d))=interior (affineBasisHull q) := by rw [hQ,hHull]
  let M := Host.referenceAffineMeshOn e (unsplitReferenceTemplate q hQq)
    (returnedReference_domain R host H hQ e href)
  let N := referenceTemplate R.mesh host
  apply meshFace_eq_of_hull_eq M N
  · exact simplicialComplexAffineImage_image_face _ e.toAffineMap e.injective (fullSimplexComplex_cell_mem q)
  · exact fullSimplexComplex_cell_mem (FixedChart.referenceBasis R.mesh host)
  · rw [convexHull_finset_affineImage,coe_basisCellVertices,coe_basisCellVertices]
    change e '' affineBasisHull q=affineBasisHull (FixedChart.referenceBasis R.mesh host)
    rw [← hHull,href,FixedChart.referenceBasis_hull]

theorem returnedReference_boundary (F : BoundaryFittedMesh H.refDomain)
    (hboundary : simplexBoundaryComplex q≤F.complex) :
    simplexBoundaryComplex (FixedChart.referenceBasis R.mesh host)≤
      (returnedReferenceMesh R host H hQ e href F).complex := by
  have hV := returnedReference_vertices R host H hQ q hHull e href
  intro t ht
  let s : Finset (E d) := t.image e.symm.toAffineMap
  have hback : s.image e.toAffineMap=t := by
    dsimp only [s]
    rw [Finset.image_image]
    have heq : (e.toAffineMap : E d → E d) ∘ e.symm.toAffineMap = id := by
      funext x
      exact e.apply_symm_apply x
    rw [heq,Finset.image_id]
  have hsV : s⊆basisCellVertices q := by
    apply (Finset.image_subset_image_iff e.injective).mp
    erw [hback,hV]
    exact ht.2.1
  have hsneq : s≠basisCellVertices q := by
    intro hs
    apply ht.2.2
    rw [← hback,hs,hV]
  have hs : s∈(simplexBoundaryComplex q).faces := ⟨ht.1.image e.symm,hsV,hsneq⟩
  rw [← hback]
  exact simplicialComplexAffineImage_image_face F.complex e.toAffineMap e.injective
    (hboundary hs)

end Boundary

end RitzPk.Completion.Geometry.SuppliedFamily
