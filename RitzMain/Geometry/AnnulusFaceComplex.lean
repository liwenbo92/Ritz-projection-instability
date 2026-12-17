import RitzMain.Geometry.FaceClosedPolytopalCover
import RitzMain.Geometry.FrustumPolytopeVertices

/-!
The actual face-closed finite family underlying the homothetic annulus.
Both radial ends are a specified subfamily consisting of all cells contained
in the literal union of the two scaled frontiers. Their cell membership and
exact coverage are derived from the actual frustum end faces and the original
supporting-face cover, without a boundary-decomposition premise.
-/

set_option autoImplicit false
open Set
open scoped Pointwise Classical

namespace RitzMain.Geometry.Collar
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def annulusFaceCells (V : Finset E) (a b : ℝ) : Set (Set E) :=
  polytopalFaceClosure (polytopeFrustumCells V a b)

def annulusEndRegion (V : Finset E) (a b : ℝ) : Set E :=
  a • frontier (convexHull ℝ (V : Set E)) ∪ b • frontier (convexHull ℝ (V : Set E))

def annulusEndCells (V : Finset E) (a b : ℝ) : Set (Set E) :=
  {F | F ∈ annulusFaceCells V a b ∧ F ⊆ annulusEndRegion V a b}

theorem mem_annulusFaceCells (V : Finset E) (a b : ℝ) (F : Set E) :
    F ∈ annulusFaceCells V a b ↔
      F.Nonempty ∧ ∃ W ∈ polytopeFrustumCells V a b, IsExposed ℝ W F := Iff.rfl

theorem mem_annulusEndCells (V : Finset E) (a b : ℝ) (F : Set E) :
    F ∈ annulusEndCells V a b ↔
      F ∈ annulusFaceCells V a b ∧ F ⊆ annulusEndRegion V a b := Iff.rfl

theorem finite_annulusFaceCells (V : Finset E) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (annulusFaceCells V a b).Finite :=
  finite_polytopalFaceClosure (finite_polytopeFrustumCells V a b)
    (fun _ hW => polytopeFrustumCells_finite_vertex_hull V ha hab hW)

theorem annulusFaceCells_nonempty (V : Finset E) {a b : ℝ} {F : Set E}
    (hF : F ∈ annulusFaceCells V a b) : F.Nonempty := hF.1

theorem annulusFaceCells_finite_vertex_hull (V : Finset E) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) {F : Set E} (hF : F ∈ annulusFaceCells V a b) :
    ∃ U : Finset E, convexHull ℝ (U : Set E) = F :=
  polytopalFaceClosure_finite_vertex_hull
    (fun _ hW => polytopeFrustumCells_finite_vertex_hull V ha hab hW) hF

theorem annulusFaceCells_convex_compact (V : Finset E) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) {F : Set E} (hF : F ∈ annulusFaceCells V a b) :
    Convex ℝ F ∧ IsCompact F :=
  polytopalFaceClosure_convex_compact
    (fun _ hW => polytopeFrustumCells_finite_vertex_hull V ha hab hW) hF

theorem annulusFaceCells_closed_under_subfaces (V : Finset E) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) {F G : Set E} (hF : F ∈ annulusFaceCells V a b)
    (hG : IsExposed ℝ F G) (hne : G.Nonempty) : G ∈ annulusFaceCells V a b :=
  polytopalFaceClosure_closed_under_subfaces
    (fun _ hW => polytopeFrustumCells_finite_vertex_hull V ha hab hW) hF hG hne

theorem annulusFaceCells_inter_isExposed (V : Finset E)
    (h0 : (0 : E) ∈ interior (convexHull ℝ (V : Set E))) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) {F G : Set E}
    (hF : F ∈ annulusFaceCells V a b) (hG : G ∈ annulusFaceCells V a b) :
    IsExposed ℝ F (F ∩ G) ∧ IsExposed ℝ G (F ∩ G) :=
  polytopalFaceClosure_inter_isExposed
    (fun _ hW => polytopeFrustumCells_finite_vertex_hull V ha hab hW)
    (fun _ hU _ hW => polytopeFrustumCells_inter_isExposed V h0 ha hU hW) hF hG

theorem annulusFaceCells_closed_under_inter (V : Finset E)
    (h0 : (0 : E) ∈ interior (convexHull ℝ (V : Set E))) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) {F G : Set E}
    (hF : F ∈ annulusFaceCells V a b) (hG : G ∈ annulusFaceCells V a b)
    (hne : (F ∩ G).Nonempty) : F ∩ G ∈ annulusFaceCells V a b :=
  annulusFaceCells_closed_under_subfaces V ha hab hF
    (annulusFaceCells_inter_isExposed V h0 ha hab hF hG).1 hne

theorem sUnion_annulusFaceCells (V : Finset E)
    (h0 : (0 : E) ∈ interior (convexHull ℝ (V : Set E))) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    ⋃₀ annulusFaceCells V a b = homotheticAnnulus (convexHull ℝ (V : Set E)) a b := by
  rw [annulusFaceCells, sUnion_polytopalFaceClosure]
  exact sUnion_polytopeFrustumCells V h0 ha (lt_of_lt_of_le ha hab)

theorem annulusFaceCells_original_mem (V : Finset E) {a b : ℝ} (hab : a ≤ b)
    {W : Set E} (hW : W ∈ polytopeFrustumCells V a b) : W ∈ annulusFaceCells V a b :=
  original_mem_polytopalFaceClosure hW (polytopeFrustumCells_nonempty V hab hW)

/-- The actual inner end of each original proper face is a cell in the
face-closed annulus family. -/
theorem annulusFaceCells_inner_end_mem (V : Finset E)
    (h0 : (0 : E) ∈ interior (convexHull ℝ (V : Set E))) {a b : ℝ} (hab : a ≤ b)
    {G : Set E} (hG : G ∈ properSupportingFaces (convexHull ℝ (V : Set E))) :
    a • G ∈ annulusFaceCells V a b := by
  obtain ⟨x, hx⟩ := hG.1
  exact ⟨⟨a • x, smul_mem_smul_set hx⟩, radialFrustum a b G, ⟨G, hG, rfl⟩,
    (polytopeFrustumCells_ends_isExposed V h0 hG hab).1⟩

theorem annulusFaceCells_outer_end_mem (V : Finset E)
    (h0 : (0 : E) ∈ interior (convexHull ℝ (V : Set E))) {a b : ℝ} (hab : a ≤ b)
    {G : Set E} (hG : G ∈ properSupportingFaces (convexHull ℝ (V : Set E))) :
    b • G ∈ annulusFaceCells V a b := by
  obtain ⟨x, hx⟩ := hG.1
  exact ⟨⟨b • x, smul_mem_smul_set hx⟩, radialFrustum a b G, ⟨G, hG, rfl⟩,
    (polytopeFrustumCells_ends_isExposed V h0 hG hab).2⟩

theorem annulusEndCells_subset (V : Finset E) (a b : ℝ) :
    annulusEndCells V a b ⊆ annulusFaceCells V a b := fun _ hF => hF.1

theorem finite_annulusEndCells (V : Finset E) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (annulusEndCells V a b).Finite :=
  (finite_annulusFaceCells V ha hab).subset (annulusEndCells_subset V a b)

theorem annulusEndCells_nonempty (V : Finset E) {a b : ℝ} {F : Set E}
    (hF : F ∈ annulusEndCells V a b) : F.Nonempty := hF.1.1

theorem annulusEndCells_finite_vertex_hull (V : Finset E) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) {F : Set E} (hF : F ∈ annulusEndCells V a b) :
    ∃ U : Finset E, convexHull ℝ (U : Set E) = F :=
  annulusFaceCells_finite_vertex_hull V ha hab hF.1

theorem annulusEndCells_convex_compact (V : Finset E) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) {F : Set E} (hF : F ∈ annulusEndCells V a b) :
    Convex ℝ F ∧ IsCompact F := annulusFaceCells_convex_compact V ha hab hF.1

/-- This is a lower subfamily under literal inclusion among the actual
annulus cells. Arbitrary non-polytopal subsets are not declared cells. -/
theorem annulusEndCells_down_closed (V : Finset E) {a b : ℝ} {F G : Set E}
    (hF : F ∈ annulusEndCells V a b) (hG : G ∈ annulusFaceCells V a b) (hGF : G ⊆ F) :
    G ∈ annulusEndCells V a b := ⟨hG, hGF.trans hF.2⟩

theorem annulusEndCells_closed_under_subfaces (V : Finset E) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) {F G : Set E} (hF : F ∈ annulusEndCells V a b)
    (hG : IsExposed ℝ F G) (hne : G.Nonempty) : G ∈ annulusEndCells V a b :=
  annulusEndCells_down_closed V hF
    (annulusFaceCells_closed_under_subfaces V ha hab hF.1 hG hne) hG.subset

theorem annulusEndCells_inter_isExposed (V : Finset E)
    (h0 : (0 : E) ∈ interior (convexHull ℝ (V : Set E))) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) {F G : Set E}
    (hF : F ∈ annulusEndCells V a b) (hG : G ∈ annulusEndCells V a b) :
    IsExposed ℝ F (F ∩ G) ∧ IsExposed ℝ G (F ∩ G) :=
  annulusFaceCells_inter_isExposed V h0 ha hab hF.1 hG.1

theorem annulusEndCells_inner_end_mem (V : Finset E)
    (h0 : (0 : E) ∈ interior (convexHull ℝ (V : Set E))) {a b : ℝ} (hab : a ≤ b)
    {G : Set E} (hG : G ∈ properSupportingFaces (convexHull ℝ (V : Set E))) :
    a • G ∈ annulusEndCells V a b := by
  refine ⟨annulusFaceCells_inner_end_mem V h0 hab hG, ?_⟩
  exact (smul_set_mono (proper_exposed_subset_frontier hG.2.2 hG.2.1)).trans
    subset_union_left

theorem annulusEndCells_outer_end_mem (V : Finset E)
    (h0 : (0 : E) ∈ interior (convexHull ℝ (V : Set E))) {a b : ℝ} (hab : a ≤ b)
    {G : Set E} (hG : G ∈ properSupportingFaces (convexHull ℝ (V : Set E))) :
    b • G ∈ annulusEndCells V a b := by
  refine ⟨annulusFaceCells_outer_end_mem V h0 hab hG, ?_⟩
  exact (smul_set_mono (proper_exposed_subset_frontier hG.2.2 hG.2.1)).trans
    subset_union_right

/-- The end subfamily covers both entire scaled frontiers, by actual
supporting faces of the original polytope. -/
theorem sUnion_annulusEndCells (V : Finset E)
    (h0 : (0 : E) ∈ interior (convexHull ℝ (V : Set E))) {a b : ℝ} (hab : a ≤ b) :
    ⋃₀ annulusEndCells V a b = annulusEndRegion V a b := by
  apply Subset.antisymm
  · rintro x ⟨F, hF, hx⟩
    exact hF.2 hx
  · intro x hx
    have hclosed := (V.finite_toSet.isCompact_convexHull ℝ).isClosed
    rcases hx with hx | hx
    · obtain ⟨y, hy, rfl⟩ := mem_smul_set.mp hx
      obtain ⟨G, hG, hyG⟩ := exists_proper_supporting_face_of_mem_frontier
        (convex_convexHull ℝ _) hclosed h0 hy
      exact ⟨a • G, annulusEndCells_inner_end_mem V h0 hab hG, smul_mem_smul_set hyG⟩
    · obtain ⟨y, hy, rfl⟩ := mem_smul_set.mp hx
      obtain ⟨G, hG, hyG⟩ := exists_proper_supporting_face_of_mem_frontier
        (convex_convexHull ℝ _) hclosed h0 hy
      exact ⟨b • G, annulusEndCells_outer_end_mem V h0 hab hG, smul_mem_smul_set hyG⟩

end
end RitzMain.Geometry.Collar
