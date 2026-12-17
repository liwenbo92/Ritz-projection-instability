import RitzPk.Geometry.PhysicalMeshJoin
import RitzMain.Geometry.SimplexFillingPurity

/-! A common cover by literal faces implies equality of all whole-hull
trace faces. The cover need only contain the specified boundary set.
No vertex-only boundary test is used. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk
open Set RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open scoped Classical
variable {d : ℕ} {I : Type*} {D U : TopologicalSpace.Opens (E d)}

theorem traceFaceSets_subset_of_common_cover
    (M : BoundaryFittedMesh D) (N : BoundaryFittedMesh U)
    (B : Set (E d)) (edge : I → Finset (E d))
    (hM : ∀ i, edge i ∈ M.complex.faces)
    (hN : ∀ i, edge i ∈ N.complex.faces)
    (hB : B ⊆ ⋃ i, convexHull ℝ (edge i : Set (E d))) :
    traceFaceSets M B ⊆ traceFaceSets N B := by
  rintro S ⟨s,hs,rfl,hsub⟩
  have hne := M.complex.nonempty_of_mem_faces hs
  have hc : s.centroid ℝ id ∈ convexHull ℝ (s : Set (E d)) := s.centroid_mem_convexHull hne
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hB (hsub hc))
  have hsi : s ⊆ edge i := face_centroid_mem_other_face_implies_subset M.complex hs (hM i) hi
  exact ⟨s,N.complex.down_closed (hN i) hsi hne,rfl,hsub⟩

theorem traceFaceSets_eq_of_common_cover
    (M : BoundaryFittedMesh D) (N : BoundaryFittedMesh U)
    (B : Set (E d)) (edge : I → Finset (E d))
    (hM : ∀ i, edge i ∈ M.complex.faces)
    (hN : ∀ i, edge i ∈ N.complex.faces)
    (hB : B ⊆ ⋃ i, convexHull ℝ (edge i : Set (E d))) :
    traceFaceSets M B = traceFaceSets N B :=
  Subset.antisymm (traceFaceSets_subset_of_common_cover M N B edge hM hN hB)
    (traceFaceSets_subset_of_common_cover N M B edge hN hM hB)
end RitzPk
