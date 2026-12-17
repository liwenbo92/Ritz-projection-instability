import RitzMain.Geometry.MiddleOuterTrace
import RitzMain.Geometry.ConeSimplicialComplex

/-!
The boundary trace constructed from an actual filled finite polytope complex.

The trace retains precisely the old simplices subordinate to one original
proper supporting face. Actual supporting cuts prove frontier coverage from
the filling's space equality. No separate boundary witness or induced
restriction equality on the nonconvex frontier is an input.
-/

set_option autoImplicit false
open Set
open scoped Classical

namespace RitzMain.Geometry.Collar
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def coreBoundaryTrace (V : Finset E) (D : _root_.Geometry.SimplicialComplex ℝ E) :
    _root_.Geometry.SimplicialComplex ℝ E :=
  properBoundaryTrace (convexHull ℝ (V : Set E)) D

theorem coreBoundaryTrace_mem_faces (V : Finset E)
    (D : _root_.Geometry.SimplicialComplex ℝ E) (s : Finset E) :
    s ∈ (coreBoundaryTrace V D).faces ↔
      s ∈ D.faces ∧ ∃ G ∈ properSupportingFaces (convexHull ℝ (V : Set E)), (s : Set E) ⊆ G :=
  Iff.rfl

theorem coreBoundaryTrace_le (V : Finset E) (D : _root_.Geometry.SimplicialComplex ℝ E) :
    coreBoundaryTrace V D ≤ D := properBoundaryTrace_le _ D

theorem coreBoundaryTrace_finite_faces (V : Finset E)
    (D : _root_.Geometry.SimplicialComplex ℝ E) (hDfinite : D.faces.Finite) :
    (coreBoundaryTrace V D).faces.Finite := properBoundaryTrace_finite_faces _ D hDfinite

theorem coreBoundaryTrace_faces_subordinate (V : Finset E)
    (D : _root_.Geometry.SimplicialComplex ℝ E) :
    boundaryFacesSubordinate (convexHull ℝ (V : Set E)) (coreBoundaryTrace V D) :=
  fun _ hs => hs.2

/-- Actual supporting-face cuts give the entire frontier without a supplied
boundary complex or a frontier-induced restriction hypothesis. -/
theorem coreBoundaryTrace_space (V : Finset E)
    (h0 : (0 : E) ∈ interior (convexHull ℝ (V : Set E)))
    (D : _root_.Geometry.SimplicialComplex ℝ E)
    (hDspace : D.space = convexHull ℝ (V : Set E)) :
    (coreBoundaryTrace V D).space = frontier (convexHull ℝ (V : Set E)) := by
  have hclosed := (V.finite_toSet.isCompact_convexHull ℝ).isClosed
  apply properBoundaryTrace_space _ D (convex_convexHull ℝ _) hclosed h0
  · rw [hDspace]
  · intro x hx
    rw [hDspace]
    simpa only [hclosed.closure_eq] using hx.1

theorem coreBoundaryTrace_vertices (V : Finset E)
    (h0 : (0 : E) ∈ interior (convexHull ℝ (V : Set E)))
    (D : _root_.Geometry.SimplicialComplex ℝ E) :
    (coreBoundaryTrace V D).vertices = D.vertices ∩ frontier (convexHull ℝ (V : Set E)) :=
  properBoundaryTrace_vertices _ D (convex_convexHull ℝ _)
    (V.finite_toSet.isCompact_convexHull ℝ).isClosed h0

theorem coreBoundaryTrace_restrict_face (V : Finset E)
    (D : _root_.Geometry.SimplicialComplex ℝ E) {G : Set E}
    (hG : G ∈ properSupportingFaces (convexHull ℝ (V : Set E))) :
    restrictComplex (coreBoundaryTrace V D) G = restrictComplex D G :=
  properBoundaryTrace_restrict_face _ D hG

theorem coreBoundaryTrace_restrict_subset_face (V : Finset E)
    (D : _root_.Geometry.SimplicialComplex ℝ E) {G S : Set E}
    (hG : G ∈ properSupportingFaces (convexHull ℝ (V : Set E))) (hSG : S ⊆ G) :
    restrictComplex (coreBoundaryTrace V D) S = restrictComplex D S :=
  properBoundaryTrace_restrict_subset_face _ D hG hSG

theorem coreBoundaryTrace_restrict_face_space (V : Finset E)
    (D : _root_.Geometry.SimplicialComplex ℝ E)
    (hDspace : D.space = convexHull ℝ (V : Set E)) {G : Set E}
    (hG : G ∈ properSupportingFaces (convexHull ℝ (V : Set E))) :
    (restrictComplex (coreBoundaryTrace V D) G).space = G := by
  calc
    _ = D.space ∩ G := properBoundaryTrace_restrict_face_space _ D
      (by rw [hDspace]) hG
    _ = G := by
      rw [hDspace]
      exact inter_eq_right.mpr hG.2.2.subset

theorem coreBoundaryTrace_original_face_cut (V : Finset E)
    (D : _root_.Geometry.SimplicialComplex ℝ E)
    (hDspace : D.space = convexHull ℝ (V : Set E)) {G : Set E}
    (hG : G ∈ properSupportingFaces (convexHull ℝ (V : Set E)))
    {s : Finset E} (hs : s ∈ D.faces) :
    convexHull ℝ (s : Set E) ∩ G = convexHull ℝ ((s : Set E) ∩ G) :=
  properBoundaryTrace_original_face_cut _ D (by rw [hDspace]) hG hs

theorem coreBoundaryTrace_face_hull_subset_frontier (V : Finset E)
    (D : _root_.Geometry.SimplicialComplex ℝ E) {s : Finset E}
    (hs : s ∈ (coreBoundaryTrace V D).faces) :
    convexHull ℝ (s : Set E) ⊆ frontier (convexHull ℝ (V : Set E)) :=
  subordinate_face_hull_subset_frontier (convex_convexHull ℝ _)
    (coreBoundaryTrace_faces_subordinate V D) hs

/-- Construct the original-face-subordinate boundary of any actual finite
filling. Every boundary property below is an output of the displayed trace. -/
theorem exists_core_boundary_trace (V : Finset E)
    (h0 : (0 : E) ∈ interior (convexHull ℝ (V : Set E)))
    (D : _root_.Geometry.SimplicialComplex ℝ E)
    (hDspace : D.space = convexHull ℝ (V : Set E)) (hDfinite : D.faces.Finite) :
    ∃ Kp : _root_.Geometry.SimplicialComplex ℝ E,
      Kp = coreBoundaryTrace V D ∧ Kp ≤ D ∧ Kp.faces.Finite ∧
      Kp.space = frontier (convexHull ℝ (V : Set E)) ∧
      boundaryFacesSubordinate (convexHull ℝ (V : Set E)) Kp ∧
      Kp.vertices = D.vertices ∩ frontier (convexHull ℝ (V : Set E)) ∧
      ∀ G ∈ properSupportingFaces (convexHull ℝ (V : Set E)),
        restrictComplex Kp G = restrictComplex D G ∧ (restrictComplex Kp G).space = G := by
  refine ⟨coreBoundaryTrace V D, rfl, coreBoundaryTrace_le V D,
    coreBoundaryTrace_finite_faces V D hDfinite, coreBoundaryTrace_space V h0 D hDspace,
    coreBoundaryTrace_faces_subordinate V D, coreBoundaryTrace_vertices V h0 D, ?_⟩
  intro G hG
  exact ⟨coreBoundaryTrace_restrict_face V D hG, coreBoundaryTrace_restrict_face_space V D hDspace hG⟩

end
end RitzMain.Geometry.Collar
