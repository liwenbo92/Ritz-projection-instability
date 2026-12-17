import RitzMain.Realization.GridAffineCutClosure
import RitzMain.Realization.FullCenterFlags
import RitzMain.Realization.ActualCutFlagGeometry

/-! The physical centroid triangulation of the actual affine grid cut. -/

set_option autoImplicit false
open Set
open scoped Classical
noncomputable section

namespace RitzMain.Geometry.SmoothCut
open RitzMain.Analysis.Sobolev RitzMain.Geometry.Collar RitzMain.Geometry.OrderedRefinement
open RitzMain.Geometry.AffineInterpolation (nodal)

variable {d : ℕ}
local notation "Complex" => _root_.Geometry.SimplicialComplex ℝ (E d)

/-- The literal height tuple is sampled at the actual top-cell vertices. -/
def gridCutHeightTuple (R : Complex) (v : E d → ℝ) (s : simplicialTopCells R) : Fin (d + 1) → ℝ :=
  v ∘ physicalTopCellBasis R s

theorem gridAffineCutCell_eq_affineCutBody (R : Complex) (v : E d → ℝ) (s : simplicialTopCells R) :
    gridAffineCutCell R v s = affineCutBody (basisCellVertices (physicalTopCellBasis R s))
      (nodal (physicalTopCellBasis R s) (gridCutHeightTuple R v s)) := by
  unfold gridAffineCutCell affineCutBody
  rw [physicalTopBasis_vertices]
  rfl

theorem gridCutHeightTuple_ne_zero (R : Complex) (v : E d → ℝ)
    (hnz : ∀ z ∈ R.vertices, v z ≠ 0) (s : simplicialTopCells R) (i : Fin (d + 1)) :
    gridCutHeightTuple R v s i ≠ 0 := by
  have hx : physicalTopCellBasis R s i ∈ s.val := by
    change physicalTopCellBasis R s i ∈ (s.val : Set (E d))
    rw [← range_physicalTopCellBasis R s]
    exact mem_range_self i
  exact hnz _ (R.mem_vertices.mpr (R.down_closed s.property.1
    (Finset.singleton_subset_iff.mpr hx) (Finset.singleton_nonempty _)))

theorem gridCutFace_center_mem_intrinsicInterior (R : Complex) (v : E d → ℝ)
    (hnz : ∀ z ∈ R.vertices, v z ≠ 0) {G : Set (E d)} (hG : G ∈ gridAffineCutFaceFamily R v) :
    canonicalCutFaceCentroid G ∈ intrinsicInterior ℝ G := by
  obtain ⟨hGne, _P, ⟨t, rfl⟩, hEx⟩ := hG
  let q := gridCutHeightTuple R v t
  let σ (i : Fin (d + 1)) := decide (q i < 0)
  have hSign (i : Fin (d + 1)) : (q i < 0 ↔ σ i = true) ∧ (0 < q i ↔ σ i = false) := by
    rcases lt_or_gt_of_ne (gridCutHeightTuple_ne_zero R v hnz t i) with h | h
    · change q i < 0 at h
      simp [σ, h, not_lt_of_ge h.le]
    · change 0 < q i at h
      simp [σ, h, not_lt_of_ge h.le]
  rw [gridAffineCutCell_eq_affineCutBody] at hEx
  exact canonicalCutFaceCentroid_mem_intrinsicInterior (physicalTopCellBasis R t) σ q
    (fun i => (hSign i).1) (fun i => (hSign i).2) hEx hGne

/-- A finite conforming physical triangulation with the exact cut carrier,
interior and frontier. Each full actual cell is the centroid image of a
strict flag of exposed faces of one literal clipped original top cell. -/
theorem exists_gridAffineCut_centroidTriangulation (R : Complex) (hR : R.faces.Finite)
    (b : AffineBasis (Fin (d + 1)) ℝ (E d)) (hspace : R.space = affineBasisHull b)
    (v : E d → ℝ) (hnz : ∀ z ∈ R.vertices, v z ≠ 0)
    (hInside : gridNegativeSet R v ⊆ interior R.space) :
    ∃ L : Complex, L.space = closure (gridNegativeSet R v) ∧ L.faces.Finite ∧
      (∀ s ∈ L.faces, interior (convexHull ℝ (s : Set (E d))) ⊆ gridNegativeSet R v) ∧
      (∀ x ∈ frontier (gridNegativeSet R v), ∃ s ∈ L.faces,
        x ∈ convexHull ℝ (s : Set (E d)) ∧ convexHull ℝ (s : Set (E d)) ⊆ frontier (gridNegativeSet R v)) ∧
      (∀ P ∈ gridAffineCutFaceFamily R v, (restrictComplex L P).space = P) ∧
      ∀ s ∈ L.faces, s.card = d + 1 →
        ∃ (t : simplicialTopCells R) (G : Fin (d + 1) → Set (E d)), StrictMono G ∧
          (∀ j, (G j).Nonempty ∧ IsExposed ℝ (gridAffineCutCell R v t) (G j) ∧ polytopalFaceRank (G j) = j.val) ∧
          range (fun j => canonicalCutFaceCentroid (G j)) = (s : Set (E d)) := by
  let C := gridAffineCutFaceFamily R v
  obtain ⟨hCf, hCne, hCpoly, hCmeet, hCfaces⟩ := gridAffineCutFaceFamily_structure R hR v
  obtain ⟨L, hLspace, hLf, hLcover, hLflag⟩ :=
    exists_polytopal_centerFlag_triangulation C canonicalCutFaceCentroid hCf hCne hCpoly hCmeet hCfaces
      (fun _ hG => gridCutFace_center_mem_intrinsicInterior R v hnz hG)
  have hspaceL := hLspace.trans (closure_gridNegativeSet_eq_cut_union R hR b hspace v hnz).symm
  refine ⟨L, hspaceL, hLf, ?_, gridCut_boundaryHull_cover R hR b hspace v hnz hInside L hLcover,
    hLcover, ?_⟩
  · intro s hs
    rw [← interior_closure_gridNegativeSet R hR b hspace v hnz hInside, ← hspaceL]
    exact interior_mono (L.convexHull_subset_space hs)
  · intro s hs hcard
    obtain ⟨P, hP, hPflag⟩ := hLflag s hs
    obtain ⟨G, hStrict, hG, hImage⟩ := hPflag.exists_strictMono_full
      (show Module.finrank ℝ (E d) = d from finrank_euclideanSpace_fin) hcard hCne hCmeet
    obtain ⟨hPne, _Q, ⟨t, rfl⟩, hPEx⟩ := hP
    have hT : gridAffineCutCell R v t ∈ C :=
      original_mem_polytopalFaceClosure (mem_range_self t) (hPne.mono hPEx.subset)
    refine ⟨t, G, hStrict, fun j => ⟨hCne _ (hG j).1, ?_, (hG j).2.2⟩, hImage⟩
    have hSubset := (hG j).2.1.trans hPEx.subset
    have hMeet := (hCmeet _ hT _ (hG j).1).1
    rwa [inter_eq_right.mpr hSubset] at hMeet

end RitzMain.Geometry.SmoothCut
