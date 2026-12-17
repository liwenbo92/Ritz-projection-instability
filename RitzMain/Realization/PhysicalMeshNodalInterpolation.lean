import RitzMain.Geometry.AffineInterpolation
import RitzMain.Analysis.SimplicialAffineP1

/-! Literal scalar affine interpolation on a finite physical simplicial complex. -/
set_option autoImplicit false
open Set RitzMain.Analysis RitzMain.Analysis.Sobolev

namespace RitzMain.Geometry
noncomputable section

open AffineInterpolation

variable {d : ℕ} (K : _root_.Geometry.SimplicialComplex ℝ (E d))

/-- The affine basis is exactly the full face's physical vertices. -/
def fullPhysicalCellBasis (s : simplicialTopCells K) : AffineBasis (↥s.val) ℝ (E d) := by
  have hcard : Fintype.card (↥s.val) = Module.finrank ℝ (E d) + 1 := by
    simpa only [Fintype.card_coe, E, finrank_euclideanSpace_fin] using s.property.2
  exact ⟨Subtype.val, K.indep s.property.1,
    (K.indep s.property.1).affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr hcard⟩

@[simp] theorem fullPhysicalCellBasis_apply (s : simplicialTopCells K) (i : ↥s.val) :
    fullPhysicalCellBasis K s i = (i : E d) := rfl

@[simp] theorem fullPhysicalCellBasis_range (s : simplicialTopCells K) :
    range (fullPhysicalCellBasis K s) = (s.val : Set (E d)) := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact i.property
  · intro hx
    exact ⟨⟨x, hx⟩, rfl⟩

/-- An actual full-face interpolant chosen at every point of the carrier. -/
def simplicialNodalInterpolant (u : E d → ℝ) (x : E d) : ℝ := by
  classical
  exact if hx : ∃ s : simplicialTopCells K, x ∈ simplicialTopCellHull K s then
    nodal (fullPhysicalCellBasis K hx.choose) (u ∘ fullPhysicalCellBasis K hx.choose) x
  else 0

/-- The choice is immaterial on the actual common face. -/
theorem simplicialNodalInterpolant_on_cell (u : E d → ℝ) (s : simplicialTopCells K) :
    EqOn (simplicialNodalInterpolant K u)
      (nodal (fullPhysicalCellBasis K s) (u ∘ fullPhysicalCellBasis K s))
      (simplicialTopCellHull K s) := by
  intro x hx
  classical
  have h : ∃ t : simplicialTopCells K, x ∈ simplicialTopCellHull K t := ⟨s, hx⟩
  rw [simplicialNodalInterpolant, dif_pos h]
  apply nodal_eq_on_shared_vertices_hull
  rw [fullPhysicalCellBasis_range, fullPhysicalCellBasis_range,
    ← K.convexHull_inter_convexHull h.choose.property.1 s.property.1]
  exact ⟨h.choose_spec, hx⟩

/-- Full faces cover the entire convex carrier, including its boundary. -/
theorem physicalCellHulls_cover_convex_carrier (hfinite : K.faces.Finite)
    {P : Set (E d)} (hP : Convex ℝ P) (hinterior : (interior P).Nonempty)
    (hspace : K.space = P) : P = ⋃ s : simplicialTopCells K, simplicialTopCellHull K s := by
  have hc := Collar.finite_complex_space_eq_union_full_faces_of_convex_body
    K hfinite P hP hinterior hspace
  ext x
  constructor
  · intro hx
    rw [← hspace, hc] at hx
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp hx
    have htop : s ∈ simplicialTopCells K :=
      ⟨hs.1, by simpa only [E, finrank_euclideanSpace_fin] using hs.2⟩
    exact mem_iUnion.mpr ⟨⟨s, htop⟩, hxs⟩
  · intro hx
    obtain ⟨s, hs⟩ := mem_iUnion.mp hx
    rw [← hspace]
    exact K.convexHull_subset_space s.property.1 hs

/-- The full-face affine pieces glue continuously on the physical box. -/
theorem simplicialNodalInterpolant_continuousOn (u : E d → ℝ) (hfinite : K.faces.Finite)
    {P : Set (E d)} (hP : Convex ℝ P) (hinterior : (interior P).Nonempty)
    (hspace : K.space = P) : ContinuousOn (simplicialNodalInterpolant K u) P := by
  letI : Fintype (simplicialTopCells K) := (simplicialTopCells_finite K hfinite).fintype
  rw [physicalCellHulls_cover_convex_carrier K hfinite hP hinterior hspace]
  apply (locallyFinite_of_finite (simplicialTopCellHull K)).continuousOn_iUnion
  · exact fun s => (simplicialTopCellHull_isCompact K s).isClosed
  · intro s
    exact (nodal_continuous _ _).continuousOn.congr (simplicialNodalInterpolant_on_cell K u s)

/-- The interpolant takes the prescribed value at each vertex of every face. -/
theorem simplicialNodalInterpolant_at_vertex (u : E d → ℝ) (hfinite : K.faces.Finite)
    {P : Set (E d)} (hP : Convex ℝ P) (hinterior : (interior P).Nonempty)
    (hspace : K.space = P) {s : Finset (E d)} (hs : s ∈ K.faces)
    {x : E d} (hx : x ∈ s) : simplicialNodalInterpolant K u x = u x := by
  obtain ⟨t, ht, hst, hc⟩ := Collar.finite_complex_face_contained_full_face_of_convex_body
    K hfinite P hP hinterior hspace hs
  let T : simplicialTopCells K := ⟨t, ht, by
    simpa only [E, finrank_euclideanSpace_fin] using hc⟩
  let j : ↥T.val := ⟨x, hst hx⟩
  have hxh : x ∈ simplicialTopCellHull K T := subset_convexHull ℝ _ (hst hx)
  exact (simplicialNodalInterpolant_on_cell K u T hxh).trans
    (nodal_vertex (fullPhysicalCellBasis K T) (u ∘ fullPhysicalCellBasis K T) j)

end
end RitzMain.Geometry
