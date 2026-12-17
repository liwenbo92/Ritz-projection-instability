import RitzPk.Completion.Geometry.FixedHostReplacementGeometry
import RitzPk.Geometry.PhysicalMeshJoin

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace RitzPk.Completion.Geometry.SuppliedFamily
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open Set Metric
open scoped Classical

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

theorem referenceOpen_frontier (M : MappedMesh Ω) (host : Fin M.n) :
    frontier (FixedHost.referenceOpen M host : Set (E d))=
      frontier (M.T host).refCell := by
  have hc : closure (interior (M.T host).refCell)=(M.T host).refCell :=
    FixedHost.referenceOpen_closure M host
  change closure (interior (M.T host).refCell)\interior (interior (M.T host).refCell)=
    closure (M.T host).refCell\interior (M.T host).refCell
  rw [hc,interior_interior,(Host.chart_ref_compact (M.T host)).isClosed.closure_eq]

/-- The template has the entire original simplex, with no subdivided
outer facets and no altered reference open domain. -/
def referenceTemplate (M : MappedMesh Ω) (host : Fin M.n) :
    BoundaryFittedMesh (FixedHost.referenceOpen M host) where
  complex := fullSimplexComplex (FixedChart.referenceBasis M host)
  finite_faces := fullSimplexComplex_finite_faces _
  carrier_eq := by
    rw [fullSimplexComplex_space,FixedHost.referenceOpen_closure]
    exact (M.refSimplex host).symm
  interior_fit := by
    intro s
    apply interior_mono
    have hs := (fullSimplexComplex (FixedChart.referenceBasis M host)).convexHull_subset_space
      s.property.1
    rw [fullSimplexComplex_space] at hs
    change _ ⊆ convexHull ℝ (range (M.vertices host)) at hs
    rw [← M.refSimplex host] at hs
    exact hs
  boundary_fit := by
    intro x hx
    have hx' : x∈(simplexBoundaryComplex (FixedChart.referenceBasis M host)).space := by
      rw [simplexBoundaryComplex_space]
      change x ∈ frontier (convexHull ℝ (range (M.vertices host)))
      rw [← M.refSimplex host,← referenceOpen_frontier]
      exact hx
    obtain ⟨s,hs,hxs⟩ := _root_.Geometry.SimplicialComplex.mem_space_iff.mp hx'
    refine ⟨s,simplexBoundaryComplex_le_full _ hs,hxs,?_⟩
    rw [referenceOpen_frontier,M.refSimplex host]
    exact simplex_finset_vertex_face_subset_frontier (FixedChart.referenceBasis M host) s hs.2.1 hs.2.2

@[simp] theorem referenceTemplate_complex (M : MappedMesh Ω) (host : Fin M.n) :
    (referenceTemplate M host).complex=fullSimplexComplex (FixedChart.referenceBasis M host) := rfl

/-- The actual complete trace equality identifies actual simplex faces,
using both meshes' nondegenerate face vertices. Equal convex hulls of
arbitrary point sets would not justify this conclusion. -/
theorem boundary_le_of_template_trace (M : MappedMesh Ω) (host : Fin M.n)
    (N : BoundaryFittedMesh (FixedHost.referenceOpen M host))
    (htrace : traceFaceSets N (frontier (FixedHost.referenceOpen M host : Set (E d)))=
      traceFaceSets (referenceTemplate M host)
        (frontier (FixedHost.referenceOpen M host : Set (E d)))) :
    simplexBoundaryComplex (FixedChart.referenceBasis M host)≤N.complex := by
  have he := hullRestricted_eq_of_traceFaceSets N (referenceTemplate M host) _ htrace
  intro s hs
  have hwhole : convexHull ℝ (s:Set (E d))⊆
      frontier (FixedHost.referenceOpen M host : Set (E d)) := by
    rw [referenceOpen_frontier,M.refSimplex host]
    exact simplex_finset_vertex_face_subset_frontier (FixedChart.referenceBasis M host) s hs.2.1 hs.2.2
  have hmem : s∈(hullRestrictedComplex (referenceTemplate M host).complex
      (frontier (FixedHost.referenceOpen M host : Set (E d)))).faces :=
    ⟨simplexBoundaryComplex_le_full _ hs,hwhole⟩
  rw [← he] at hmem
  exact hmem.1

end RitzPk.Completion.Geometry.SuppliedFamily
