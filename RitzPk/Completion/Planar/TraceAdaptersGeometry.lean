import RitzMain.Realization.PhysicalNodalGluing
import RitzPk.Completion.Planar.GeometryData
import RitzMain.Geometry.SimplexBoundaryComplex
import RitzMain.Geometry.SimplexFillingPurity

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set
open scoped Classical

variable {alpha : ℝ} {p : Parameters}

/-- Exposed singleton faces identify the literal vertices of a simplex. -/
theorem trace_basis_vertex_extreme {d : ℕ}
    (b : AffineBasis (Fin (d+1)) ℝ (E d)) (i : Fin (d+1)) :
    b i ∈ Set.extremePoints ℝ (convexHull ℝ (range b)) := by
  have h := (RitzMain.Geometry.Collar.simplex_vertex_face_isExposed b
    ({i} : Set (Fin (d+1)))).isExtreme
  have hs : IsExtreme ℝ (convexHull ℝ (range b)) ({b i} : Set (E d)) := by
    simpa only [image_singleton, convexHull_singleton] using h
  exact hs.mem_extremePoints

/-- Equality of actual hulls forces every original simplex vertex into
the other generating set. An arbitrary replacement set is not assumed
to be a face or a basis in this elementary lemma. -/
theorem trace_basis_range_subset_of_hull_eq {d : ℕ}
    (b : AffineBasis (Fin (d+1)) ℝ (E d)) (S : Set (E d))
    (h : convexHull ℝ (range b) = convexHull ℝ S) : range b ⊆ S := by
  rintro x ⟨i, rfl⟩
  apply extremePoints_convexHull_subset (𝕜 := ℝ)
  rw [← h]
  exact trace_basis_vertex_extreme b i

def traceEdgeVertices (p : Parameters) (e : Fin 4) : Finset (E 2) :=
  {ofPoint (RitzPk.PlanarGeometry.parent p.u (edgeVertices e 0)),
    ofPoint (RitzPk.PlanarGeometry.parent p.u (edgeVertices e 1))}

def traceEdgeCapOwner : Fin 4 → Fin 2 := ![1,0,0,1]

/-- The complete closed edge is parametrized on the entire unit interval. -/
theorem traceEdgeHull_parameter (p : Parameters) (e : Fin 4) (x : E 2) :
    x ∈ convexHull ℝ (traceEdgeVertices p e : Set (E 2)) ↔
      ∃ t : ℝ, t ∈ Icc (0 : ℝ) 1 ∧ edgePoint p e t = x := by
  simp only [traceEdgeVertices, Finset.coe_insert, Finset.coe_singleton,
    convexHull_pair, segment_eq_image, mem_image, edgePoint]

theorem traceEdgePoint_mem_hull (p : Parameters) (e : Fin 4)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    edgePoint p e t ∈ convexHull ℝ (traceEdgeVertices p e : Set (E 2)) :=
  (traceEdgeHull_parameter p e _).mpr ⟨t, ht, rfl⟩

namespace PhysicalModel
variable (R : PhysicalModel alpha p)

/-- The actual cap has the original extreme vertices because its whole
cell is the original ordinary triangle. This uses actual hull equality. -/
theorem traceEdge_vertices_in_cap (e : Fin 4) :
    traceEdgeVertices p e ⊆ (R.capIndex (traceEdgeCapOwner e)).val := by
  let t := R.capIndex (traceEdgeCapOwner e)
  let b := physicalTopCellBasis R.geometry.capMesh.complex t
  let v : Fin 3 → E 2 := fun i => ofPoint (RitzPk.PlanarGeometry.parent p.u
    (RitzPk.PlanarGeometry.parentCapFaces (traceEdgeCapOwner e) i))
  have hh : convexHull ℝ (range b) = convexHull ℝ (range v) := by
    unfold b
    rw [range_physicalTopCellBasis]
    exact R.capCells_eq (traceEdgeCapOwner e)
  have hv := trace_basis_range_subset_of_hull_eq b (range v) hh
  unfold b at hv
  rw [range_physicalTopCellBasis] at hv
  have hsub : t.val ⊆ Finset.univ.image v := by
    intro x hx
    obtain ⟨i, rfl⟩ := hv hx
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have heq : t.val = Finset.univ.image v :=
    Finset.eq_of_subset_of_card_le hsub
      (Finset.card_image_le.trans (by rw [t.property.2]; simp))
  let owner : Fin 4 → Fin 2 → Fin 3 := ![![0,1],![1,0],![2,0],![1,2]]
  have hown (a : Fin 4) (j : Fin 2) :
      RitzPk.PlanarGeometry.parentCapFaces (traceEdgeCapOwner a) (owner a j) =
        edgeVertices a j := by
    fin_cases a <;> fin_cases j <;> rfl
  have hin (j : Fin 2) :
      ofPoint (RitzPk.PlanarGeometry.parent p.u (edgeVertices e j)) ∈ t.val := by
    rw [heq]
    exact Finset.mem_image.mpr ⟨owner e j, Finset.mem_univ _, by simp only [v, hown]⟩
  intro x hx
  simp only [traceEdgeVertices, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact hin 0
  · exact hin 1

theorem traceEdge_mem_cap_faces (e : Fin 4) :
    traceEdgeVertices p e ∈ R.geometry.capMesh.complex.faces :=
  R.geometry.capMesh.complex.down_closed
    (R.capIndex (traceEdgeCapOwner e)).property.1 (R.traceEdge_vertices_in_cap e)
    (by simp [traceEdgeVertices])

theorem traceEdgeHull_subset_boundary (e : Fin 4) :
    convexHull ℝ (traceEdgeVertices p e : Set (E 2)) ⊆ R.geometry.Boundary := by
  intro x hx
  obtain ⟨t, ht, rfl⟩ := (traceEdgeHull_parameter p e x).mp hx
  exact R.edge_mem e t ht

/-- Matching is used on the whole edge hull, not only its endpoints. -/
theorem traceEdge_frame_face (e : Fin 4) :
    ∃ s ∈ R.geometry.frameMesh.complex.faces,
      convexHull ℝ (s : Set (E 2)) = convexHull ℝ (traceEdgeVertices p e : Set (E 2)) := by
  have hc : convexHull ℝ (traceEdgeVertices p e : Set (E 2)) ∈
      traceFaceSets R.geometry.capMesh R.geometry.Boundary :=
    ⟨traceEdgeVertices p e, R.traceEdge_mem_cap_faces e, rfl,
      R.traceEdgeHull_subset_boundary e⟩
  have hf : convexHull ℝ (traceEdgeVertices p e : Set (E 2)) ∈
      traceFaceSets R.geometry.frameMesh R.geometry.Boundary := by
    rw [R.geometry.rootMatch]
    exact hc
  obtain ⟨s, hs, he, _⟩ := hf
  exact ⟨s, hs, he.symm⟩

/-- Restriction to an original edge uses one actual whole frame cell. -/
theorem traceEdge_owner_exists (e : Fin 4) :
    ∃ s : R.geometry.Cell,
      convexHull ℝ (traceEdgeVertices p e : Set (E 2)) ⊆ R.geometry.cells s := by
  obtain ⟨f, hf, he⟩ := R.traceEdge_frame_face e
  obtain ⟨s, hfs⟩ := face_in_topCell R.geometry.frameMesh hf
  refine ⟨s, ?_⟩
  rw [← he]
  exact convexHull_mono (show (f : Set (E 2)) ⊆ s.val from hfs)

/-- Every actual boundary face has one complete original-edge owner.
The positive centroid detects full vertex containment in the common
physical complex; a pointwise cover alone would not suffice. -/
theorem rootFace_subset_original_edge (s : Finset (E 2))
    (hs : s ∈ R.geometry.frameMesh.complex.faces)
    (hB : convexHull ℝ (s : Set (E 2)) ⊆ R.geometry.Boundary) :
    ∃ e : Fin 4, convexHull ℝ (s : Set (E 2)) ⊆
      convexHull ℝ (traceEdgeVertices p e : Set (E 2)) := by
  have hc : s.centroid ℝ id ∈ convexHull ℝ (s : Set (E 2)) :=
    s.centroid_mem_convexHull (R.geometry.frameMesh.complex.nonempty_of_mem_faces hs)
  obtain ⟨e, t, ht, hpoint⟩ := R.edge_cover ⟨s.centroid ℝ id, hB hc⟩
  have hce : s.centroid ℝ id ∈ convexHull ℝ (traceEdgeVertices p e : Set (E 2)) := by
    change edgePoint p e t = s.centroid ℝ id at hpoint
    rw [← hpoint]
    exact traceEdgePoint_mem_hull p e t ht
  obtain ⟨f, hf, he⟩ := R.traceEdge_frame_face e
  have hcf : s.centroid ℝ id ∈ convexHull ℝ (f : Set (E 2)) := by
    rw [he]
    exact hce
  have hsf := RitzMain.Geometry.Collar.face_centroid_mem_other_face_implies_subset
    R.geometry.frameMesh.complex hs hf hcf
  refine ⟨e, ?_⟩
  rw [← he]
  exact convexHull_mono (show (s : Set (E 2)) ⊆ f from hsf)

end PhysicalModel
end RitzPk.Completion.Planar
