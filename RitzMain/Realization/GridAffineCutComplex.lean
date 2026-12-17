import RitzMain.Realization.HostNodalDeformation
import RitzMain.Geometry.FiniteHalfspaceCut
import RitzMain.Geometry.FaceClosedPolytopalCover
import RitzMain.Geometry.SimplexBoundaryComplex

/-! Literal clipped cells of a finite simplicial grid and their exposed faces. -/

set_option autoImplicit false
open Set
open scoped Classical
noncomputable section

namespace RitzMain.Geometry.SmoothCut
open RitzMain.Analysis.Sobolev RitzMain.Geometry.Collar RitzMain.Geometry.OrderedRefinement

variable {d : ℕ}
local notation "Complex" => _root_.Geometry.SimplicialComplex ℝ (E d)

/-- The height is the actual nodal affine map on the original top simplex. -/
def gridAffineCutCell (R : Complex) (v : E d → ℝ) (s : simplicialTopCells R) : Set (E d) :=
  simplicialTopCellHull R s ∩ {x | physicalCellNodalAffine R v s x ≤ 0}

def gridNegativeSet (R : Complex) (v : E d → ℝ) : Set (E d) :=
  R.space ∩ {x | physicalNodalInterpolant R v x < 0}

def gridAffineCutFamily (R : Complex) (v : E d → ℝ) : Set (Set (E d)) :=
  range (gridAffineCutCell R v)

def gridAffineCutFaceFamily (R : Complex) (v : E d → ℝ) : Set (Set (E d)) :=
  polytopalFaceClosure (gridAffineCutFamily R v)

theorem gridAffineCutCell_eq_common_sublevel (R : Complex) (v : E d → ℝ) (s : simplicialTopCells R) :
    gridAffineCutCell R v s = simplicialTopCellHull R s ∩ {x | physicalNodalInterpolant R v x ≤ 0} := by
  ext x
  constructor
  · rintro ⟨hx, ha⟩
    refine ⟨hx, ?_⟩
    change physicalNodalInterpolant R v x ≤ 0
    rwa [physicalNodalInterpolant_on_cell R v s hx]
  · rintro ⟨hx, hu⟩
    refine ⟨hx, ?_⟩
    change physicalCellNodalAffine R v s x ≤ 0
    rwa [← physicalNodalInterpolant_on_cell R v s hx]

theorem affine_apply_eq_linear_continuous_add_origin (a : E d →ᵃ[ℝ] ℝ) (x : E d) :
    a x = a.linear.toContinuousLinearMap x + a 0 := by
  change a x = a.linear x + a 0
  simpa only [vadd_eq_add, add_zero] using a.map_vadd (0 : E d) x

theorem gridAffineCutCell_finite_hull (R : Complex) (v : E d → ℝ) (s : simplicialTopCells R) :
    ∃ V : Finset (E d), convexHull ℝ (V : Set (E d)) = gridAffineCutCell R v s := by
  let a := physicalCellNodalAffine R v s
  let l := a.linear.toContinuousLinearMap
  have he (x : E d) : a x = l x + a 0 := affine_apply_eq_linear_continuous_add_origin a x
  obtain ⟨V, hV⟩ := exists_finite_convexHull_inter_halfspace s.val l (-a 0)
  refine ⟨V, hV.trans ?_⟩
  ext x
  change (x ∈ simplicialTopCellHull R s ∧ l x ≤ -a 0) ↔ (x ∈ simplicialTopCellHull R s ∧ a x ≤ 0)
  rw [he x]
  exact and_congr_right' (by constructor <;> intro h <;> linarith : l x ≤ -a 0 ↔ l x + a 0 ≤ 0)

theorem gridAffineCutCell_isCompact (R : Complex) (v : E d → ℝ) (s : simplicialTopCells R) :
    IsCompact (gridAffineCutCell R v s) := by
  obtain ⟨V, hV⟩ := gridAffineCutCell_finite_hull R v s
  rw [← hV]
  exact V.finite_toSet.isCompact_convexHull ℝ

theorem physicalTopBasis_vertices (R : Complex) (s : simplicialTopCells R) :
    basisCellVertices (physicalTopCellBasis R s) = s.val := by
  apply Finset.coe_injective
  rw [coe_basisCellVertices, range_physicalTopCellBasis]

theorem gridTopCell_inter_isExposed (R : Complex) (s t : simplicialTopCells R) :
    IsExposed ℝ (simplicialTopCellHull R s) (simplicialTopCellHull R s ∩ simplicialTopCellHull R t) := by
  change IsExposed ℝ (convexHull ℝ (s.val : Set (E d)))
    (convexHull ℝ (s.val : Set (E d)) ∩ convexHull ℝ (t.val : Set (E d)))
  rw [R.convexHull_inter_convexHull s.property.1 t.property.1, ← Finset.coe_inter,
    ← range_physicalTopCellBasis R s]
  refine simplex_finset_vertex_face_isExposed (physicalTopCellBasis R s) _ ?_
  rw [physicalTopBasis_vertices]
  exact Finset.inter_subset_left

theorem gridAffineCutCell_inter_isExposed_left (R : Complex) (v : E d → ℝ) (s t : simplicialTopCells R) :
    IsExposed ℝ (gridAffineCutCell R v s) (gridAffineCutCell R v s ∩ gridAffineCutCell R v t) := by
  have h := isExposed_inter_restrict (gridTopCell_inter_isExposed R s t)
    (show gridAffineCutCell R v s ⊆ simplicialTopCellHull R s from inter_subset_left)
  have he : (simplicialTopCellHull R s ∩ simplicialTopCellHull R t) ∩ gridAffineCutCell R v s =
      gridAffineCutCell R v s ∩ gridAffineCutCell R v t := by
    simp only [gridAffineCutCell_eq_common_sublevel]
    ext x
    simp only [mem_inter_iff]
    tauto
  rwa [he] at h

theorem gridAffineCutFamily_finite (R : Complex) (hR : R.faces.Finite) (v : E d → ℝ) :
    (gridAffineCutFamily R v).Finite := by
  letI : Fintype (simplicialTopCells R) := (simplicialTopCells_finite R hR).fintype
  exact finite_range _

theorem gridAffineCutFamily_finite_hull (R : Complex) (v : E d → ℝ) :
    ∀ P ∈ gridAffineCutFamily R v, ∃ V : Finset (E d), convexHull ℝ (V : Set (E d)) = P := by
  rintro _ ⟨s, rfl⟩
  exact gridAffineCutCell_finite_hull R v s

theorem gridAffineCutFamily_inter_isExposed (R : Complex) (v : E d → ℝ) :
    ∀ P ∈ gridAffineCutFamily R v, ∀ Q ∈ gridAffineCutFamily R v,
      IsExposed ℝ P (P ∩ Q) ∧ IsExposed ℝ Q (P ∩ Q) := by
  rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
  exact ⟨gridAffineCutCell_inter_isExposed_left R v s t, by
    simpa only [inter_comm] using gridAffineCutCell_inter_isExposed_left R v t s⟩

/-- Face closure of the literal original clipped polytopes. The result is
finite, consists of nonempty finite hulls, and has all exposed intersections
and exposed subfaces. -/
theorem gridAffineCutFaceFamily_structure (R : Complex) (hR : R.faces.Finite) (v : E d → ℝ) :
    let C := gridAffineCutFaceFamily R v
    C.Finite ∧ (∀ P ∈ C, P.Nonempty) ∧
      (∀ P ∈ C, ∃ V : Finset (E d), convexHull ℝ (V : Set (E d)) = P) ∧
      (∀ P ∈ C, ∀ Q ∈ C, IsExposed ℝ P (P ∩ Q) ∧ IsExposed ℝ Q (P ∩ Q)) ∧
      (∀ P ∈ C, ∀ F, IsExposed ℝ P F → F.Nonempty → F ∈ C) := by
  let hpoly := gridAffineCutFamily_finite_hull R v
  let hinter := gridAffineCutFamily_inter_isExposed R v
  exact ⟨finite_polytopalFaceClosure (gridAffineCutFamily_finite R hR v) hpoly,
    fun _ hP => polytopalFaceClosure_nonempty hP,
    fun _ hP => polytopalFaceClosure_finite_vertex_hull hpoly hP,
    fun _ hP _ hQ => polytopalFaceClosure_inter_isExposed hpoly hinter hP hQ,
    fun _ hP _ hPF hF => polytopalFaceClosure_closed_under_subfaces hpoly hP hPF hF⟩

theorem sUnion_gridAffineCutFamily_eq_sublevel (R : Complex) (hR : R.faces.Finite)
    (b : AffineBasis (Fin (d + 1)) ℝ (E d)) (hspace : R.space = affineBasisHull b)
    (v : E d → ℝ) : ⋃₀ gridAffineCutFamily R v = R.space ∩ {x | physicalNodalInterpolant R v x ≤ 0} := by
  have hcover : (⋃ s : simplicialTopCells R, simplicialTopCellHull R s) = R.space :=
    (physical_topCellUnion_eq_simplexHull R hR b hspace).trans hspace.symm
  rw [gridAffineCutFamily, sUnion_range, ← hcover]
  ext x
  simp only [mem_iUnion, gridAffineCutCell_eq_common_sublevel, mem_inter_iff, mem_setOf_eq]
  constructor
  · rintro ⟨s, hx, hv⟩
    exact ⟨⟨s, hx⟩, hv⟩
  · rintro ⟨⟨s, hx⟩, hv⟩
    exact ⟨s, hx, hv⟩

theorem sUnion_gridAffineCutFamily_isClosed (R : Complex) (hR : R.faces.Finite) (v : E d → ℝ) :
    IsClosed (⋃₀ gridAffineCutFamily R v) := by
  letI : Fintype (simplicialTopCells R) := (simplicialTopCells_finite R hR).fintype
  rw [gridAffineCutFamily, sUnion_range]
  exact isClosed_iUnion_of_finite (fun s => (gridAffineCutCell_isCompact R v s).isClosed)

theorem gridNegativeSet_isOpen (R : Complex) (hR : R.faces.Finite)
    (b : AffineBasis (Fin (d + 1)) ℝ (E d)) (hspace : R.space = affineBasisHull b)
    (v : E d → ℝ) (hInside : gridNegativeSet R v ⊆ interior R.space) : IsOpen (gridNegativeSet R v) := by
  have hcover : (⋃ s : simplicialTopCells R, simplicialTopCellHull R s) = R.space :=
    (physical_topCellUnion_eq_simplexHull R hR b hspace).trans hspace.symm
  have hconv : Convex ℝ (⋃ s : simplicialTopCells R, simplicialTopCellHull R s) := by
    rw [hcover, hspace]
    exact convex_convexHull ℝ _
  obtain ⟨L, hL⟩ := physicalNodalInterpolant_lipschitzOn_convex_topCellUnion R hR hconv v
  have hcont := hL.continuousOn
  rw [hcover] at hcont
  have heq : gridNegativeSet R v = interior R.space ∩ physicalNodalInterpolant R v ⁻¹' Iio 0 := by
    ext x
    exact ⟨fun hx => ⟨hInside hx, hx.2⟩, fun hx => ⟨interior_subset hx.1, hx.2⟩⟩
  rw [heq]
  exact (hcont.mono interior_subset).isOpen_inter_preimage isOpen_interior isOpen_Iio

end RitzMain.Geometry.SmoothCut
