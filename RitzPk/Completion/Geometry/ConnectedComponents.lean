import RitzPk.Geometry.IndexedBasisGeometry
import RitzPk.Completion.Geometry.ClearanceSubmesh

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry
open RitzMain.Geometry RitzMain.Analysis.Sobolev RitzMain.Geometry.OrderedRefinement Set Metric
open scoped Classical

variable {d : ℕ}

theorem open_component_isOpen (U : TopologicalSpace.Opens (E d)) (p : E d) :
    IsOpen (connectedComponentIn (U : Set (E d)) p) := by
  apply Metric.isOpen_iff.mpr
  intro x hx
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp U.isOpen x
    (connectedComponentIn_subset _ _ hx)
  refine ⟨r,hr,?_⟩
  have heq := connectedComponentIn_eq hx
  rw [heq]
  exact (convex_ball x r).isPreconnected.subset_connectedComponentIn
    (mem_ball_self hr) hball

def openComponent (U : TopologicalSpace.Opens (E d)) (p : E d) :
    TopologicalSpace.Opens (E d) :=
  ⟨connectedComponentIn (U : Set (E d)) p,open_component_isOpen U p⟩

theorem openComponent_subset (U : TopologicalSpace.Opens (E d)) (p : E d) :
    (openComponent U p : Set (E d)) ⊆ (U : Set (E d)) :=
  connectedComponentIn_subset _ _

theorem openComponent_connected (U : TopologicalSpace.Opens (E d))
    {p : E d} (hp : p ∈ (U : Set (E d))) :
    IsConnected (openComponent U p : Set (E d)) :=
  isConnected_connectedComponentIn_iff.mpr hp

/-- A component is relatively closed in the original open set.  The
proof uses a ball meeting the component, not an assertion that the
component is closed in the ambient Euclidean space. -/
theorem openComponent_closure_inter (U : TopologicalSpace.Opens (E d))
    (p : E d) :
    closure (openComponent U p : Set (E d)) ∩ (U : Set (E d)) ⊆
      (openComponent U p : Set (E d)) := by
  intro x hx
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp U.isOpen x hx.2
  obtain ⟨y,hyball,hyC⟩ := mem_closure_iff.mp hx.1 (ball x r) isOpen_ball
    (mem_ball_self hr)
  have hp : p ∈ (U : Set (E d)) :=
    connectedComponentIn_nonempty_iff.mp ⟨y,hyC⟩
  have hconn : IsPreconnected
      ((openComponent U p : Set (E d)) ∪ ball x r) :=
    IsPreconnected.union y hyC hyball isPreconnected_connectedComponentIn
      (convex_ball x r).isPreconnected
  have hsub : (openComponent U p : Set (E d)) ∪ ball x r ⊆ (U : Set (E d)) :=
    union_subset (openComponent_subset U p) hball
  exact hconn.subset_connectedComponentIn
    (Or.inl (mem_connectedComponentIn hp)) hsub (Or.inr (mem_ball_self hr))

theorem openComponent_frontier_subset (U : TopologicalSpace.Opens (E d))
    (p : E d) :
    frontier (openComponent U p : Set (E d)) ⊆ frontier (U : Set (E d)) := by
  intro x hx
  rw [frontier, U.isOpen.interior_eq]
  refine ⟨closure_mono (openComponent_subset U p) hx.1,?_⟩
  intro hxU
  exact hx.2 ((openComponent U p).isOpen.interior_eq.symm ▸
    openComponent_closure_inter U p ⟨hx.1,hxU⟩)

theorem openComponent_mono {U V : TopologicalSpace.Opens (E d)}
    (p : E d) (hUV : (U : Set (E d)) ⊆ (V : Set (E d))) :
    (openComponent U p : Set (E d)) ⊆ (openComponent V p : Set (E d)) :=
  connectedComponentIn_mono p hUV

/-- Strict nesting is inherited by the components containing one fixed
seed.  It uses connectedness of the *old closure*, not mesh nesting. -/
theorem openComponent_strictNested {U V : TopologicalSpace.Opens (E d)}
    {p : E d} (hp : p ∈ (U : Set (E d)))
    (hUV : closure (U : Set (E d)) ⊆ (V : Set (E d))) :
    closure (openComponent U p : Set (E d)) ⊆
      (openComponent V p : Set (E d)) := by
  exact (openComponent_connected U hp).closure.isPreconnected.subset_connectedComponentIn
    (subset_closure (mem_connectedComponentIn hp))
    ((closure_mono (openComponent_subset U p)).trans hUV)

variable {I : Type*} [Fintype I]
variable (b : I → AffineBasis (Fin (d+1)) ℝ (E d)) (p : E d)

/-- Assignment means the entire open simplex is in the component.  It
is derived from one interior intersection in the theorem below. -/
def connectedCellIndex :=
  {i : I // interior (basisHull b i) ⊆
    (openComponent (basisUnionOpen b) p : Set (E d))}

noncomputable instance connectedCellFintype : Fintype (connectedCellIndex b p) :=
  Fintype.ofInjective (fun i : connectedCellIndex b p => i.val) (fun _ _ h => Subtype.ext h)

def connectedCellBases (i : connectedCellIndex b p) :
    AffineBasis (Fin (d+1)) ℝ (E d) := b i.val

theorem connectedCellIndex_of_meets (i : I)
    (h : (interior (basisHull b i) ∩
      (openComponent (basisUnionOpen b) p : Set (E d))).Nonempty) :
    interior (basisHull b i) ⊆
      (openComponent (basisUnionOpen b) p : Set (E d)) := by
  obtain ⟨x,hxi,hxC⟩ := h
  have heq := connectedComponentIn_eq hxC
  change _ ⊆ connectedComponentIn _ p
  rw [heq]
  exact ((convex_convexHull ℝ (range (b i))).interior.isPreconnected).subset_connectedComponentIn
    hxi (interior_mono (subset_iUnion (basisHull b) i))

theorem connectedCellHull_subset_closure (i : connectedCellIndex b p) :
    basisHull (connectedCellBases b p) i ⊆
      closure (openComponent (basisUnionOpen b) p : Set (E d)) := by
  change basisHull b i.val ⊆ _
  rw [← basisHull_regular b i.val]
  exact closure_mono i.property

/-- The actual component is the interior of the union of its assigned
whole cells.  No cells are split at a component boundary. -/
theorem connectedCell_domain_eq :
    (basisUnionOpen (connectedCellBases b p) : Set (E d)) =
      (openComponent (basisUnionOpen b) p : Set (E d)) := by
  have hsub : basisUnion (connectedCellBases b p) ⊆ basisUnion b := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i.val,hi⟩
  apply Subset.antisymm
  · intro x hx
    apply openComponent_closure_inter (basisUnionOpen b) p
    refine ⟨?_,interior_mono hsub hx⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp (interior_subset hx)
    exact connectedCellHull_subset_closure b p i hi
  · apply interior_maximal _ (openComponent (basisUnionOpen b) p).isOpen
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp
      (interior_subset (openComponent_subset (basisUnionOpen b) p hx))
    have hcl : x ∈ closure (interior (basisHull b i)) := by
      rwa [basisHull_regular]
    obtain ⟨y,hyC,hyi⟩ := mem_closure_iff.mp hcl
      (openComponent (basisUnionOpen b) p : Set (E d))
      (openComponent (basisUnionOpen b) p).isOpen hx
    exact mem_iUnion.mpr
      ⟨⟨i,connectedCellIndex_of_meets b p i ⟨y,hyi,hyC⟩⟩,hi⟩

def connectedCellDomain : TopologicalSpace.Opens (E d) :=
  basisUnionOpen (connectedCellBases b p)

theorem connectedCellDomain_connected
    (hp : p ∈ (basisUnionOpen b : Set (E d))) :
    IsConnected (connectedCellDomain b p : Set (E d)) := by
  rw [connectedCellDomain,connectedCell_domain_eq]
  exact openComponent_connected _ hp

theorem connectedCellDomain_closure :
    closure (connectedCellDomain b p : Set (E d)) =
      basisUnion (connectedCellBases b p) := basisUnion_regular _

variable (hc : ∀ i j, basisHull b i ∩ basisHull b j =
  convexHull ℝ (range (b i) ∩ range (b j)))

def connectedCellMesh : BoundaryFittedMesh (connectedCellDomain b p) :=
  basisUnionMesh (connectedCellBases b p) (fun i j => hc i.val j.val)

/-- Every actual top cell is one of the original full hulls. -/
theorem connectedCellMesh_topCell
    (s : simplicialTopCells (connectedCellMesh b p hc).complex) :
    ∃ i : I, simplicialTopCellHull (connectedCellMesh b p hc).complex s =
      basisHull b i := by
  obtain ⟨i,rfl⟩ := basisTopIndex_surj (connectedCellBases b p)
    (fun i j => hc i.val j.val) s
  exact ⟨i.val,basisTopIndex_hull _ _ i⟩

theorem connectedCellMesh_bounds (a B κ : ℝ)
    (hb : ∀ i, a ≤ diam (basisHull b i) ∧ diam (basisHull b i) ≤ B ∧
      0 < physicalInradius (basisHull b i) ∧
      diam (basisHull b i)/physicalInradius (basisHull b i) ≤ κ) :
    (∀ s : simplicialTopCells (connectedCellMesh b p hc).complex,
      a ≤ diam (simplicialTopCellHull _ s) ∧
      diam (simplicialTopCellHull _ s) ≤ B) ∧
      (connectedCellMesh b p hc).ShapeBound κ := by
  constructor
  · intro s
    obtain ⟨i,hi⟩ := connectedCellMesh_topCell b p hc s
    rw [hi]
    exact ⟨(hb i).1,(hb i).2.1⟩
  · intro s
    obtain ⟨i,hi⟩ := connectedCellMesh_topCell b p hc s
    rw [hi]
    exact (hb i).2.2

end RitzPk.Completion.Geometry
