import RitzPk.Completion.Core.FacetPathsLocal
import RitzPk.Completion.Core.FacetPathsCover
import RitzMain.Analysis.BarycentricStiffness

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion
open RitzMain.Analysis.Sobolev Set Metric
open scoped Classical

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}

/-- The finite union of actual faces of codimension at least two. -/
def facetPathSingularSet (M : BoundaryFittedMesh D) : Set (E d) :=
  ⋃ f ∈ {f ∈ M.complex.faces | f.card < d}, convexHull ℝ (f : Set (E d))

theorem facetPathSingularSet_isClosed (M : BoundaryFittedMesh D) :
    IsClosed (facetPathSingularSet M) := by
  have hfinite : {f ∈ M.complex.faces | f.card < d}.Finite :=
    M.finite_faces.subset (fun _ hf => hf.1)
  exact hfinite.isClosed_biUnion
    (fun f _ => (f.finite_toSet.isCompact_convexHull ℝ).isClosed)

/-- Positivity of all barycentric coordinates in a full-cell interior
excludes the hull of every actual face with fewer vertices. -/
theorem topCellInterior_disjoint_lowerFace (M : BoundaryFittedMesh D)
    (s : simplicialTopCells M.complex) (f : Finset (E d))
    (hf : f ∈ M.complex.faces) (hcard : f.card < d+1) :
    Disjoint (interior (simplicialTopCellHull M.complex s))
      (convexHull ℝ (f : Set (E d))) := by
  classical
  have hnot : ¬ s.val ⊆ f := by
    intro hsf
    have hle := Finset.card_le_card hsf
    rw [s.property.2] at hle
    omega
  obtain ⟨z, hz, hzf⟩ := Finset.not_subset.mp hnot
  let B := physicalTopCellBasis M.complex s
  have hzr : z ∈ range B := by
    rw [range_physicalTopCellBasis]
    exact hz
  obtain ⟨i, hi⟩ := hzr
  apply Set.disjoint_left.mpr
  intro x hx hxf
  have hp : 0 < B.coord i x := by
    change x ∈ interior (convexHull ℝ (s.val : Set (E d))) at hx
    rw [← range_physicalTopCellBasis M.complex s, AffineBasis.interior_convexHull] at hx
    exact hx i
  have hint : x ∈ convexHull ℝ ((s.val : Set (E d)) ∩ (f : Set (E d))) :=
    M.complex.inter_subset_convexHull s.property.1 hf ⟨interior_subset hx, hxf⟩
  have hz0 : EqOn (B.coord i) (AffineMap.const ℝ (E d) (0 : ℝ))
      (convexHull ℝ ((s.val : Set (E d)) ∩ (f : Set (E d)))) := by
    apply (AffineMap.eqOn_affineSpan ?_).mono (convexHull_subset_affineSpan _)
    rintro y ⟨hys, hyf⟩
    have hyr : y ∈ range B := by
      rw [range_physicalTopCellBasis]
      exact hys
    obtain ⟨j, rfl⟩ := hyr
    have hne : i ≠ j := by
      rintro rfl
      exact hzf (hi ▸ hyf)
    exact B.coord_apply_ne hne
  exact (ne_of_gt hp) (hz0 hint)

/-- The actual full-cell interior misses the entire lower-face union. -/
theorem topCellInterior_subset_compl_facetPathSingularSet (M : BoundaryFittedMesh D)
    (s : simplicialTopCells M.complex) :
    interior (simplicialTopCellHull M.complex s) ⊆ (facetPathSingularSet M)ᶜ := by
  intro x hx hsing
  obtain ⟨f, hf, hxf⟩ := mem_iUnion₂.mp hsing
  exact Set.disjoint_left.mp
    (topCellInterior_disjoint_lowerFace M s f hf.1
      (lt_trans hf.2 (Nat.lt_succ_self d))) hx hxf

/-- Outside the lower-face union, a shared point of distinct top cells
is on a complete facet, and yields the original strong adjacency in U. -/
theorem interiorFacetAdjacentOn_of_meet_outside_singular (hd : 0 < d)
    (M : BoundaryFittedMesh D) (U : TopologicalSpace.Opens (E d))
    {s t : simplicialTopCells M.complex} (hne : s ≠ t)
    {x : E d} (hx : x ∈ (U : Set (E d)) \ facetPathSingularSet M)
    (hxs : x ∈ simplicialTopCellHull M.complex s)
    (hxt : x ∈ simplicialTopCellHull M.complex t) :
    InteriorFacetAdjacentOn M U s t := by
  classical
  let f : Finset (E d) := s.val ∩ t.val
  have hxf : x ∈ convexHull ℝ (f : Set (E d)) := by
    simpa only [f, Finset.coe_inter] using
      M.complex.inter_subset_convexHull s.property.1 t.property.1 ⟨hxs, hxt⟩
  have hfne : f.Nonempty := convexHull_nonempty_iff.mp ⟨x, hxf⟩
  have hf : f ∈ M.complex.faces :=
    M.complex.down_closed s.property.1 Finset.inter_subset_left hfne
  have hnot : ¬ f.card < d := by
    intro hsmall
    exact hx.2 (mem_iUnion₂.mpr ⟨f, ⟨hf, hsmall⟩, hxf⟩)
  have hle : f.card ≤ d := topCell_inter_card_le M hne
  have hcard : f.card = d := by omega
  exact interiorFacetAdjacentOn_of_common_facet_point hd M U hne f hf hcard
    Finset.inter_subset_left Finset.inter_subset_right x hxf hx.1

/-- Conditional consumer of the precise remaining topological step.
The original selected-cell producer still has only the actual-open
connectedness and coverage hypotheses. -/
theorem selectedInteriorFacet_connected_of_punctured_preconnected (hd : 2 ≤ d)
    (M : BoundaryFittedMesh D) (A : Finset (simplicialTopCells M.complex))
    (U : TopologicalSpace.Opens (E d))
    (hpre : IsPreconnected ((U : Set (E d)) \ facetPathSingularSet M))
    (hcover : (U : Set (E d)) ⊆ selectedCellCarrier M A)
    (hinterior : ∀ s ∈ A, interior (simplicialTopCellHull M.complex s) ⊆
      (U : Set (E d))) :
    ∀ s t : {i : simplicialTopCells M.complex // i ∈ A},
      Relation.ReflTransGen
        (fun s t : {i : simplicialTopCells M.complex // i ∈ A} =>
          InteriorFacetAdjacentOn M U s.val t.val) s t := by
  classical
  letI : Fintype (simplicialTopCells M.complex) :=
    (simplicialTopCells_finite M.complex M.finite_faces).fintype
  apply facetPath_of_preconnected_finite_closed_cover
    ((U : Set (E d)) \ facetPathSingularSet M)
    (fun s : {i : simplicialTopCells M.complex // i ∈ A} =>
      simplicialTopCellHull M.complex s.val)
    (fun s t => InteriorFacetAdjacentOn M U s.val t.val) hpre
    (fun s => (simplicialTopCellHull_isCompact M.complex s.val).isClosed)
  · intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp (hcover hx.1)
    exact mem_iUnion.mpr ⟨⟨s, hs⟩, hxs⟩
  · intro s
    have hne : (interior (simplicialTopCellHull M.complex s.val)).Nonempty := by
      change (interior (convexHull ℝ (s.val.val : Set (E d)))).Nonempty
      rw [← range_physicalTopCellBasis M.complex s.val]
      exact affineBasisHull_interior_nonempty _
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, ⟨hinterior s.val s.property hx,
      topCellInterior_subset_compl_facetPathSingularSet M s.val hx⟩, interior_subset hx⟩
  · intro s t hmeet
    by_cases hst : s = t
    · subst t
      exact .refl
    · obtain ⟨x, hx, hxs, hxt⟩ := hmeet
      have hne : s.val ≠ t.val := fun h => hst (Subtype.ext h)
      exact Relation.ReflTransGen.single
        (interiorFacetAdjacentOn_of_meet_outside_singular (by omega) M U hne hx hxs hxt)

end RitzPk.Completion
