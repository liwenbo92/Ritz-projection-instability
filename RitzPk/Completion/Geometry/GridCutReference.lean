import RitzMain.Realization.GridAffineCutClosure
import RitzMain.Realization.AdmissibleRitzBackground
import RitzMain.Realization.PhysicalSupportedCellEnergy

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.P18
open Set RitzMain.Analysis.Sobolev RitzMain.Geometry
open RitzMain.Geometry.Collar RitzMain.Geometry.SmoothCut
open scoped Classical

variable {d : ℕ}
local notation "Grid" => _root_.Geometry.SimplicialComplex ℝ (E d)

def negativeOpen (p : E d → ℝ) (hc : Continuous p) : TopologicalSpace.Opens (E d) :=
  ⟨{x | p x < 0},isOpen_lt hc continuous_const⟩

/-- This is an assertion on the entire closed simplex. -/
def GridAffine (R : Grid) (p : E d → ℝ) : Prop :=
  ∀ t : simplicialTopCells R, ∃ a : E d →ᵃ[ℝ] ℝ, EqOn p a (simplicialTopCellHull R t)

theorem exists_nodal_cut_mesh (R : Grid) (hR : R.faces.Finite)
    (b : AffineBasis (Fin (d+1)) ℝ (E d)) (hspace : R.space = affineBasisHull b)
    (v : E d → ℝ) (hnz : ∀ z ∈ R.vertices, v z ≠ 0)
    (D : TopologicalSpace.Opens (E d)) (hD : (D : Set (E d)) = gridNegativeSet R v) :
    ∃ M : BoundaryFittedMesh D,
      (∀ P ∈ gridAffineCutFaceFamily R v, (restrictComplex M.complex P).space = P) ∧
      ∀ s ∈ M.complex.faces, ∃ t : simplicialTopCells R,
        convexHull ℝ (s : Set (E d)) ⊆ gridAffineCutCell R v t := by
  have hin : gridNegativeSet R v ⊆ interior R.space :=
    interior_maximal inter_subset_left (hD ▸ D.isOpen)
  let C := gridAffineCutFaceFamily R v
  obtain ⟨hCf,hne,hpoly,hmeet,hclosed⟩ := gridAffineCutFaceFamily_structure R hR v
  obtain ⟨L,hLspace,hLf,_,hLcover,hLsub⟩ :=
    exists_prescribed_polytopal_triangulation C ∅ (empty_subset _) hne hpoly hmeet hclosed
      (fun _ hp => False.elim hp) (⊥ : Grid)
      (by simp only [_root_.Geometry.SimplicialComplex.space_bot,sUnion_empty])
      (by rw [_root_.Geometry.SimplicialComplex.faces_bot]; exact finite_empty)
      (by
        intro s hs
        rw [_root_.Geometry.SimplicialComplex.faces_bot] at hs
        exact False.elim hs) hCf
  have hcarrier : L.space = closure (D : Set (E d)) := by
    rw [hD,closure_gridNegativeSet_eq_cut_union R hR b hspace v hnz]
    exact hLspace
  have hint (s : simplicialTopCells L) : interior (simplicialTopCellHull L s) ⊆ D := by
    change interior (simplicialTopCellHull L s) ⊆ (D : Set (E d))
    have hreg : interior (closure (D : Set (E d))) = (D : Set (E d)) := by
      rw [hD]
      exact interior_closure_gridNegativeSet R hR b hspace v hnz hin
    rw [← hreg,← hcarrier]
    exact interior_mono (L.convexHull_subset_space s.property.1)
  refine ⟨{ complex := L
            finite_faces := hLf
            carrier_eq := hcarrier
            interior_fit := hint
            boundary_fit := ?_ },hLcover,?_⟩
  · rw [hD]
    exact gridCut_boundaryHull_cover R hR b hspace v hnz hin L hLcover
  · intro s hs
    obtain ⟨P,hP,hsub⟩ := hLsub s hs
    obtain ⟨_,_,⟨t,rfl⟩,hface⟩ := hP
    obtain ⟨V,hV⟩ := gridAffineCutCell_finite_hull R v t
    exact ⟨t,convexHull_min (hsub.trans hface.subset)
      (hV ▸ convex_convexHull ℝ (V : Set (E d)))⟩

/-- Distinct parent interiors cannot contain the same full child. No
uniqueness is asserted for a vertex or a lower-dimensional child. -/
theorem grid_parent_unique (L R : Grid) (s : simplicialTopCells L)
    {t u : simplicialTopCells R}
    (ht : simplicialTopCellHull L s ⊆ simplicialTopCellHull R t)
    (hu : simplicialTopCellHull L s ⊆ simplicialTopCellHull R u) : t = u := by
  have hi : (interior (simplicialTopCellHull L s)).Nonempty := by
    rw [simplicialTopCellHull,← range_physicalTopCellBasis L s]
    exact affineBasisHull_interior_nonempty (physicalTopCellBasis L s)
  obtain ⟨x,hx⟩ := hi
  by_contra h
  exact Set.disjoint_left.mp (physicalTopCellInteriors_pairwise_disjoint R h)
    (interior_mono ht hx) (interior_mono hu hx)

/-- The two uses of nodal interpolation need no common indexing of a
simplex's vertices. Affine equality on its vertex set is sufficient. -/
theorem GridAffine.nodal_eq {R : Grid} {p : E d → ℝ} (ha : GridAffine R p)
    (hR : R.faces.Finite) (b : AffineBasis (Fin (d+1)) ℝ (E d))
    (hspace : R.space = affineBasisHull b) : EqOn (physicalNodalInterpolant R p) p R.space := by
  intro x hx
  have hcov := (physical_topCellUnion_eq_simplexHull R hR b hspace).trans hspace.symm
  obtain ⟨t,ht⟩ := mem_iUnion.mp (hcov.symm ▸ hx)
  obtain ⟨a,he⟩ := ha t
  have hv : EqOn (physicalCellNodalAffine R p t) a (t.val : Set (E d)) := by
    intro z hz
    exact (physicalCellNodalAffine_at_vertex R p t hz).trans
      (he (subset_convexHull ℝ _ hz))
  have hag : EqOn (physicalCellNodalAffine R p t) a (simplicialTopCellHull R t) :=
    (AffineMap.eqOn_affineSpan hv).mono (convexHull_subset_affineSpan _)
  exact (physicalNodalInterpolant_on_cell R p t ht).trans ((hag ht).trans (he ht).symm)

section Sublevel
variable (R : _root_.Geometry.SimplicialComplex ℝ (E d)) (hR : R.faces.Finite)
    (b : AffineBasis (Fin (d+1)) ℝ (E d)) (hspace : R.space = affineBasisHull b)
    (p : E d → ℝ) (hc : Continuous p) (ha : GridAffine R p)
    (hnz : ∀ z ∈ R.vertices, p z ≠ 0) (hpos : ∀ x, x ∉ R.space → 0 < p x)

include hR b hspace ha hpos in
theorem negativeOpen_eq_grid :
    (negativeOpen p hc : Set (E d)) = gridNegativeSet R p := by
  have he := ha.nodal_eq hR b hspace
  ext x
  change p x < 0 ↔ x ∈ R.space ∧ physicalNodalInterpolant R p x < 0
  constructor
  · intro hx
    have h : x ∈ R.space := by
      by_contra h
      exact hx.not_ge (hpos x h).le
    exact ⟨h,(he h).trans_lt hx⟩
  · rintro ⟨hx,h⟩
    exact (he hx).symm.trans_lt h

include hR b hspace ha hnz hpos in
theorem negativeOpen_geometry :
    closure (negativeOpen p hc : Set (E d)) = {x | p x ≤ 0} ∧
    frontier (negativeOpen p hc : Set (E d)) = {x | p x = 0} ∧
    interior (closure (negativeOpen p hc : Set (E d))) = (negativeOpen p hc : Set (E d)) := by
  have hD := negativeOpen_eq_grid R hR b hspace p hc ha hpos
  have he := ha.nodal_eq hR b hspace
  have hin : gridNegativeSet R p ⊆ interior R.space :=
    interior_maximal inter_subset_left (hD ▸ (negativeOpen p hc).isOpen)
  have hs (x : E d) (hx : p x ≤ 0) : x ∈ R.space := by
    by_contra h
    exact hx.not_gt (hpos x h)
  rw [hD]
  refine ⟨?_,?_,interior_closure_gridNegativeSet R hR b hspace p hnz hin⟩
  · rw [closure_gridNegativeSet_eq_sublevel R hR b hspace p hnz]
    ext x
    change (x ∈ R.space ∧ physicalNodalInterpolant R p x ≤ 0) ↔ p x ≤ 0
    exact ⟨fun h => (he h.1).symm.trans_le h.2,fun h => ⟨hs x h,(he (hs x h)).trans_le h⟩⟩
  · rw [frontier_gridNegativeSet_eq_zero R hR b hspace p hnz hin]
    ext x
    change (x ∈ R.space ∧ physicalNodalInterpolant R p x = 0) ↔ p x = 0
    exact ⟨fun h => (he h.1).symm.trans h.2,fun h => ⟨hs x h.le,(he (hs x h.le)).trans h⟩⟩

include hR b hspace ha hnz hpos in
theorem exists_grid_cut_reference :
    ∃ M : BoundaryFittedMesh (negativeOpen p hc), ∀ s : simplicialTopCells M.complex,
      ∃ t : simplicialTopCells R, simplicialTopCellHull M.complex s ⊆ simplicialTopCellHull R t := by
  obtain ⟨M,_,hsub⟩ := exists_nodal_cut_mesh R hR b hspace p hnz (negativeOpen p hc)
    (negativeOpen_eq_grid R hR b hspace p hc ha hpos)
  refine ⟨M,fun s => ?_⟩
  obtain ⟨t,ht⟩ := hsub s.val s.property.1
  exact ⟨t,ht.trans inter_subset_left⟩

end Sublevel

end RitzPk.Completion.Geometry.P18
