import RitzPk.Geometry.RegularBasisUnion
import RitzPk.Completion.Core.CompactClearance
import RitzMain.Realization.EnclosingDyadicGrid

/-!
# Actual finite clearance submeshes

Select whole full-dimensional simplices using their actual closed hulls.
The domain is the interior of their finite union; the existing regular
basis-union theorem supplies its exact closure and whole boundary faces.
The ambient open set is never replaced by the interior of its closure.

This is degree-free geometry. It neither assumes nor proves an instability
conclusion, a topology-preserving realization, or the exact cube clock.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open RitzMain.Geometry.OrderedRefinement RitzMain.Geometry.Collar
open Set Metric Filter
open scoped Classical Topology

variable {d : ℕ} {I : Type*} [Fintype I]
variable (b : I → AffineBasis (Fin (d+1)) ℝ (E d))
variable (Ω : TopologicalSpace.Opens (E d)) (t : ℝ)

def clearanceCell (i : I) : Prop :=
  ∀ x ∈ basisHull b i,
    x ∈ (Ω : Set (E d)) ∧ t ≤ infDist x (frontier (Ω : Set (E d)))

abbrev ClearanceCellIndex := {i : I // clearanceCell b Ω t i}

def clearanceBases : ClearanceCellIndex b Ω t → AffineBasis (Fin (d+1)) ℝ (E d) :=
  fun i => b i.val

def clearanceDomain : TopologicalSpace.Opens (E d) :=
  basisUnionOpen (clearanceBases b Ω t)

theorem clearanceDomain_closure :
    closure (clearanceDomain b Ω t : Set (E d)) =
      basisUnion (clearanceBases b Ω t) :=
  basisUnion_regular (clearanceBases b Ω t)

theorem clearanceDomain_compact :
    IsCompact (closure (clearanceDomain b Ω t : Set (E d))) := by
  rw [clearanceDomain_closure]
  exact isCompact_iUnion (fun i => (finite_range (b i.val)).isCompact_convexHull ℝ)

theorem clearanceDomain_inside :
    closure (clearanceDomain b Ω t : Set (E d)) ⊆ (Ω : Set (E d)) := by
  rw [clearanceDomain_closure]
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  exact (i.property x hi).1

theorem clearanceDomain_clearance {x : E d}
    (hx : x ∈ closure (clearanceDomain b Ω t : Set (E d))) :
    t ≤ infDist x (frontier (Ω : Set (E d))) := by
  rw [clearanceDomain_closure] at hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  exact (i.property x hi).2

variable (hcell : ∀ i j, basisHull b i ∩ basisHull b j =
  convexHull ℝ (range (b i) ∩ range (b j)))

include hcell in
theorem clearanceBases_inter (i j : ClearanceCellIndex b Ω t) :
    basisHull (clearanceBases b Ω t) i ∩ basisHull (clearanceBases b Ω t) j =
      convexHull ℝ (range (clearanceBases b Ω t i) ∩ range (clearanceBases b Ω t j)) :=
  hcell i.val j.val

def clearanceMesh : BoundaryFittedMesh (clearanceDomain b Ω t) :=
  basisUnionMesh (clearanceBases b Ω t) (clearanceBases_inter b Ω t hcell)

/-- A full top cell in the selected complex is one of the original full
cells, not merely a lower-dimensional vertex subset. -/
theorem clearanceMesh_top_cell
    (s : simplicialTopCells (clearanceMesh b Ω t hcell).complex) :
    ∃ i : ClearanceCellIndex b Ω t,
      simplicialTopCellHull (clearanceMesh b Ω t hcell).complex s = basisHull b i.val := by
  obtain ⟨_, i, hi⟩ :=
    (simplicialComplexFromBases_mem_faces (clearanceBases b Ω t)
      (clearanceBases_inter b Ω t hcell) s.val).mp s.property.1
  have hsub : s.val ⊆ basisCellVertices (b i.val) := by
    rw [← Finset.coe_subset, coe_basisCellVertices]
    exact hi
  have heq : s.val = basisCellVertices (b i.val) :=
    Finset.eq_of_subset_of_card_le hsub (by
      rw [physicalBasisCellVertices_card, s.property.2])
  refine ⟨i, ?_⟩
  change convexHull ℝ (s.val : Set (E d)) = convexHull ℝ (range (b i.val))
  rw [heq, coe_basisCellVertices]

theorem clearanceMesh_diameter_bounds {a H : ℝ}
    (hbounds : ∀ i, a ≤ diam (basisHull b i) ∧ diam (basisHull b i) ≤ H)
    (s : simplicialTopCells (clearanceMesh b Ω t hcell).complex) :
    a ≤ diam (simplicialTopCellHull (clearanceMesh b Ω t hcell).complex s) ∧
      diam (simplicialTopCellHull (clearanceMesh b Ω t hcell).complex s) ≤ H := by
  obtain ⟨i, hi⟩ := clearanceMesh_top_cell b Ω t hcell s
  rw [hi]
  exact hbounds i.val

theorem clearanceMesh_shape_bound {κ : ℝ}
    (hshape : ∀ i, 0 < physicalInradius (basisHull b i) ∧
      diam (basisHull b i) / physicalInradius (basisHull b i) ≤ κ) :
    (clearanceMesh b Ω t hcell).ShapeBound κ := by
  intro s
  obtain ⟨i, hi⟩ := clearanceMesh_top_cell b Ω t hcell s
  change 0 < physicalInradius (simplicialTopCellHull _ s) ∧
    diam (simplicialTopCellHull _ s) / physicalInradius (simplicialTopCellHull _ s) ≤ κ
  rw [hi]
  exact hshape i.val

/-- A full-cell diameter allowance, added to the requested clearance,
is enough to cover the entire strict core by the actual open submesh. -/
theorem deepInterior_subset_clearanceDomain
    (hfront : (frontier (Ω : Set (E d))).Nonempty)
    (hcover : (Ω : Set (E d)) ⊆ basisUnion b)
    {H : ℝ} (hdiam : ∀ i, diam (basisHull b i) ≤ H) (ht : 0 ≤ t) :
    deepInterior (Ω : Set (E d)) (H+t) ⊆ (clearanceDomain b Ω t : Set (E d)) := by
  have hopen : IsOpen (deepInterior (Ω : Set (E d)) (H+t)) :=
    Ω.isOpen.inter (isOpen_lt continuous_const (continuous_infDist_pt _))
  apply interior_maximal _ hopen
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hx.1)
  have hkeep : clearanceCell b Ω t i := by
    intro y hy
    have hdist : dist x y ≤ H :=
      (dist_le_diam_of_mem ((finite_range (b i)).isCompact_convexHull ℝ).isBounded hi hy).trans
        (hdiam i)
    have hnear : dist y x < infDist x (frontier (Ω : Set (E d))) := by
      rw [dist_comm]
      linarith [hx.2]
    have hyΩ : y ∈ (Ω : Set (E d)) :=
      ball_subset_of_clearance hfront hx.1 (le_refl _) hnear
    have htriangle := infDist_le_infDist_add_dist
      (s := frontier (Ω : Set (E d))) (x := x) (y := y)
    exact ⟨hyΩ, by linarith [hx.2]⟩
  exact mem_iUnion.mpr ⟨⟨i, hkeep⟩, hi⟩

theorem clearanceDomain_frontier_upper
    (hfront : (frontier (Ω : Set (E d))).Nonempty)
    (hcover : (Ω : Set (E d)) ⊆ basisUnion b)
    {H : ℝ} (hdiam : ∀ i, diam (basisHull b i) ≤ H) (ht : 0 ≤ t)
    {x : E d} (hx : x ∈ frontier (clearanceDomain b Ω t : Set (E d))) :
    infDist x (frontier (Ω : Set (E d))) ≤ H+t := by
  by_contra hn
  have hxΩ := clearanceDomain_inside b Ω t (frontier_subset_closure hx)
  have hxU := deepInterior_subset_clearanceDomain b Ω t hfront hcover hdiam ht
    ⟨hxΩ, lt_of_not_ge hn⟩
  exact (Set.disjoint_left.mp
    (disjoint_frontier_iff_isOpen.mpr (clearanceDomain b Ω t).isOpen)) hx hxU

/-- An exterior point is no farther from the actual boundary of an open
set than from any actual interior point. The nearest-boundary theorem is
applied to the complement; no regularity of either boundary is needed. -/
theorem frontier_distance_le_inner_distance (U : TopologicalSpace.Opens (E d))
    {y z : E d} (hy : y ∉ (U : Set (E d))) (hz : z ∈ (U : Set (E d))) :
    infDist y (frontier (U : Set (E d))) ≤ dist y z := by
  have hproper : (U : Set (E d))ᶜ ≠ univ := by
    intro heq
    have hz' : z ∈ (U : Set (E d))ᶜ := heq.symm ▸ mem_univ z
    exact hz' hz
  obtain ⟨p, hp, heq⟩ := exists_mem_frontier_infDist_compl_eq_dist hy hproper
  rw [frontier_compl] at hp
  rw [compl_compl] at heq
  exact (infDist_le_dist_of_mem hp).trans (heq ▸ infDist_le_dist_of_mem hz)

end RitzPk.Completion.Geometry
