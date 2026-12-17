import RitzPk.Completion.Core.PiecewiseAffineMesh
import RitzPk.Geometry.PhysicalMeshJoin
import RitzPk.Interface.PhysicalCapCells

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion
open RitzMain.Analysis.Sobolev Set
open scoped Classical

variable {d : ℕ}

/-- Fixed-parameter source data, with no transported geometry or trace
equivalence supplied as a field. -/
structure PiecewiseAffineFrameMap (G : PhysicalFrameGeometry d) where
  map : E d ≃ₜ E d
  frameCellAffine : ∀ i : G.Cell, ∃ A : E d ≃ᵃ[ℝ] E d, EqOn map A (G.cells i)
  capCellAffine : ∀ i : G.CapCell, ∃ A : E d ≃ᵃ[ℝ] E d, EqOn map A (G.capCells i)
  collarCellAffine : ∀ i : simplicialTopCells G.collarMesh.complex,
    ∃ A : E d ≃ᵃ[ℝ] E d,
      EqOn map A (simplicialTopCellHull G.collarMesh.complex i)
  parentImage : map '' (G.parent : Set (E d)) = (G.parent : Set (E d))
  outerImage : map '' (G.outer : Set (E d)) = (G.outer : Set (E d))
  childImage : ∀ i, map '' ((G.child i).apply '' (G.parent : Set (E d))) =
    (G.child i).apply '' (G.parent : Set (E d))
  childConjugacy : ∀ i x, x ∈ G.Boundary →
    map ((G.child i).apply x) = (G.child i).apply (map x)

namespace PiecewiseAffineFrameMap
variable {G : PhysicalFrameGeometry d} (J : PiecewiseAffineFrameMap G)

theorem parentClosureImage :
    J.map '' closure (G.parent : Set (E d)) = closure (G.parent : Set (E d)) := by
  rw [J.map.image_closure, J.parentImage]

theorem boundaryImage : J.map '' G.Boundary = G.Boundary := by
  change J.map '' frontier (G.parent : Set (E d)) = frontier (G.parent : Set (E d))
  rw [J.map.image_frontier, J.parentImage]

/-- Invariance of the closed child body follows from the actual child
homeomorphism and open-image invariance; no closed-image assumption is added. -/
theorem childClosureImage (i : Fin G.count) :
    J.map '' ((G.child i).apply '' closure (G.parent : Set (E d))) =
      (G.child i).apply '' closure (G.parent : Set (E d)) := by
  calc
    _ = J.map '' closure ((G.child i).apply '' (G.parent : Set (E d))) :=
      congrArg (fun S => J.map '' S) ((G.child i).homeomorph.image_closure _)
    _ = closure (J.map '' ((G.child i).apply '' (G.parent : Set (E d)))) :=
      J.map.image_closure _
    _ = closure ((G.child i).apply '' (G.parent : Set (E d))) :=
      congrArg closure (J.childImage i)
    _ = _ := ((G.child i).homeomorph.image_closure _).symm

theorem frameImage : J.map '' (G.frame : Set (E d)) = (G.frame : Set (E d)) := by
  calc
    _ = J.map '' ((G.parent : Set (E d)) \
        ⋃ i, (G.child i).apply '' closure (G.parent : Set (E d))) :=
      congrArg (fun S => J.map '' S) G.frameEq
    _ = (J.map '' (G.parent : Set (E d))) \
        ⋃ i, J.map '' ((G.child i).apply '' closure (G.parent : Set (E d))) := by
      rw [Set.image_diff J.map.injective, Set.image_iUnion]
    _ = (G.parent : Set (E d)) \
        ⋃ i, (G.child i).apply '' closure (G.parent : Set (E d)) := by
      simp only [J.parentImage, J.childClosureImage]
    _ = _ := G.frameEq.symm

theorem collarImage : J.map '' (G.collar : Set (E d)) = (G.collar : Set (E d)) := by
  calc
    _ = J.map '' ((G.outer : Set (E d)) \ closure (G.parent : Set (E d))) :=
      congrArg (fun S => J.map '' S) G.collarEq
    _ = (J.map '' (G.outer : Set (E d))) \ (J.map '' closure (G.parent : Set (E d))) :=
      Set.image_diff J.map.injective _ _
    _ = (G.outer : Set (E d)) \ closure (G.parent : Set (E d)) := by
      rw [J.outerImage, J.parentClosureImage]
    _ = _ := G.collarEq.symm

/-- Commutation holds on every whole subset of the actual root boundary. -/
theorem childFaceImage (i : Fin G.count) (S : Set (E d)) (hS : S ⊆ G.Boundary) :
    J.map '' ((G.child i).apply '' S) = (G.child i).apply '' (J.map '' S) := by
  ext z
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨J.map x, ⟨x, hx, rfl⟩, (J.childConjugacy i x (hS hx)).symm⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨(G.child i).apply x, ⟨x, hx, rfl⟩, J.childConjugacy i x (hS hx)⟩

theorem childBoundaryImage (i : Fin G.count) :
    J.map '' ((G.child i).apply '' G.Boundary) = (G.child i).apply '' G.Boundary := by
  rw [J.childFaceImage i G.Boundary subset_rfl, J.boundaryImage]

def transportedFrameMesh : BoundaryFittedMesh G.frame :=
  piecewiseAffineMeshImageOn G.frameMesh J.map J.frameCellAffine G.frame J.frameImage

def transportedCapMesh : BoundaryFittedMesh G.parent :=
  piecewiseAffineMeshImageOn G.capMesh J.map J.capCellAffine G.parent J.parentImage

def transportedCollarMesh : BoundaryFittedMesh G.collar :=
  piecewiseAffineMeshImageOn G.collarMesh J.map J.collarCellAffine G.collar J.collarImage

theorem frameTraceFaces : traceFaceSets J.transportedFrameMesh G.Boundary =
    (fun S => J.map '' S) '' traceFaceSets G.frameMesh G.Boundary := by
  have h := traceFaceSets_piecewiseAffineMeshImage G.frameMesh J.map J.frameCellAffine G.Boundary
  rw [J.boundaryImage] at h
  exact h

theorem capTraceFaces : traceFaceSets J.transportedCapMesh G.Boundary =
    (fun S => J.map '' S) '' traceFaceSets G.capMesh G.Boundary := by
  have h := traceFaceSets_piecewiseAffineMeshImage G.capMesh J.map J.capCellAffine G.Boundary
  rw [J.boundaryImage] at h
  exact h

theorem collarTraceFaces : traceFaceSets J.transportedCollarMesh G.Boundary =
    (fun S => J.map '' S) '' traceFaceSets G.collarMesh G.Boundary := by
  have h := traceFaceSets_piecewiseAffineMeshImage G.collarMesh J.map J.collarCellAffine G.Boundary
  rw [J.boundaryImage] at h
  exact h

theorem childFrameTraceFaces (i : Fin G.count) :
    traceFaceSets J.transportedFrameMesh ((G.child i).apply '' G.Boundary) =
      (fun S => J.map '' S) '' traceFaceSets G.frameMesh ((G.child i).apply '' G.Boundary) := by
  have h := traceFaceSets_piecewiseAffineMeshImage G.frameMesh J.map J.frameCellAffine
    ((G.child i).apply '' G.Boundary)
  rw [J.childBoundaryImage] at h
  exact h

theorem childTraceImages_commute (i : Fin G.count) :
    (fun S => J.map '' S) '' ((fun S => (G.child i).apply '' S) ''
      traceFaceSets G.capMesh G.Boundary) =
    (fun S => (G.child i).apply '' S) '' ((fun S => J.map '' S) ''
      traceFaceSets G.capMesh G.Boundary) := by
  ext T
  constructor
  · rintro ⟨_, ⟨S, hS, rfl⟩, rfl⟩
    have hB : S ⊆ G.Boundary := by
      obtain ⟨s, hs, he, hB⟩ := hS
      exact hB
    exact ⟨J.map '' S, ⟨S, hS, rfl⟩, (J.childFaceImage i S hB).symm⟩
  · rintro ⟨_, ⟨S, hS, rfl⟩, rfl⟩
    have hB : S ⊆ G.Boundary := by
      obtain ⟨s, hs, he, hB⟩ := hS
      exact hB
    exact ⟨(G.child i).apply '' S, ⟨S, hS, rfl⟩, J.childFaceImage i S hB⟩

/-- Construct the full physical frame with the same original domains,
similarities and child count, and the actual transformed finite meshes. -/
def transportedFrame : PhysicalFrameGeometry d where
  parent := G.parent
  frame := G.frame
  outer := G.outer
  collar := G.collar
  parentCompactInOuter := G.parentCompactInOuter
  parentNonempty := G.parentNonempty
  outerBounded := G.outerBounded
  count := G.count
  countPos := G.countPos
  child := G.child
  childInterior := G.childInterior
  childDisjoint := G.childDisjoint
  frameEq := G.frameEq
  frameConnected := G.frameConnected
  collarEq := G.collarEq
  frameMesh := J.transportedFrameMesh
  capMesh := J.transportedCapMesh
  collarMesh := J.transportedCollarMesh
  rootMatch := by rw [J.frameTraceFaces, J.capTraceFaces, G.rootMatch]
  collarMatch := by rw [J.collarTraceFaces, J.capTraceFaces, G.collarMatch]
  childMatch := by
    intro i
    rw [J.childFrameTraceFaces, G.childMatch, J.childTraceImages_commute, J.capTraceFaces]

def frameTopCellEquiv : G.Cell ≃ J.transportedFrame.Cell :=
  piecewiseAffineMeshTopCellEquiv G.frameMesh J.map J.frameCellAffine

def capTopCellEquiv : G.CapCell ≃ J.transportedFrame.CapCell :=
  piecewiseAffineMeshTopCellEquiv G.capMesh J.map J.capCellAffine

def collarTopCellEquiv : simplicialTopCells G.collarMesh.complex ≃
    simplicialTopCells J.transportedFrame.collarMesh.complex :=
  piecewiseAffineMeshTopCellEquiv G.collarMesh J.map J.collarCellAffine

theorem frameTopCellEquiv_hull (i : G.Cell) :
    J.transportedFrame.cells (J.frameTopCellEquiv i) = J.map '' G.cells i :=
  piecewiseAffineMeshTopCellEquiv_hull G.frameMesh J.map J.frameCellAffine i

theorem capTopCellEquiv_hull (i : G.CapCell) :
    J.transportedFrame.capCells (J.capTopCellEquiv i) = J.map '' G.capCells i :=
  piecewiseAffineMeshTopCellEquiv_hull G.capMesh J.map J.capCellAffine i

theorem frame_cellImage (i : G.Cell) :
    J.map '' G.cells i = J.transportedFrame.cells (J.frameTopCellEquiv i) :=
  (J.frameTopCellEquiv_hull i).symm

theorem cap_cellImage (i : G.CapCell) :
    J.map '' G.capCells i = J.transportedFrame.capCells (J.capTopCellEquiv i) :=
  (J.capTopCellEquiv_hull i).symm

theorem frameTopCellEquiv_incident_iff (i : G.Cell) (x : E d) :
    J.map x ∈ J.transportedFrame.cells (J.frameTopCellEquiv i) ↔ x ∈ G.cells i :=
  piecewiseAffineMeshTopCellEquiv_incident_iff G.frameMesh J.map J.frameCellAffine i x

theorem boundary_mem_iff (x : E d) : J.map x ∈ G.Boundary ↔ x ∈ G.Boundary := by
  constructor
  · intro hx
    rw [← J.boundaryImage] at hx
    obtain ⟨y, hy, he⟩ := hx
    exact J.map.injective he ▸ hy
  · intro hx
    rw [← J.boundaryImage]
    exact ⟨x, hx, rfl⟩

/-- The complete actual root boundary, transported by the same F. -/
def boundaryEquiv : G.Boundary ≃ J.transportedFrame.Boundary where
  toFun x := ⟨J.map x.val, (J.boundary_mem_iff x.val).mpr x.property⟩
  invFun x := ⟨J.map.symm x.val,
    (J.boundary_mem_iff (J.map.symm x.val)).mp (by rw [J.map.apply_symm_apply]; exact x.property)⟩
  left_inv x := Subtype.ext (J.map.symm_apply_apply x.val)
  right_inv x := Subtype.ext (J.map.apply_symm_apply x.val)

@[simp] theorem boundaryEquiv_apply_coe (x : G.Boundary) :
    (J.boundaryEquiv x).val = J.map x.val := rfl

@[simp] theorem boundaryEquiv_symm_apply_coe (x : J.transportedFrame.Boundary) :
    (J.boundaryEquiv.symm x).val = J.map.symm x.val := rfl

theorem frame_incidencePath {i j : G.Cell}
    (h : Relation.ReflTransGen (fun i j => ∃ x, x ∈ G.cells i ∧ x ∈ G.cells j) i j) :
    Relation.ReflTransGen
      (fun i j => ∃ x, x ∈ J.transportedFrame.cells i ∧ x ∈ J.transportedFrame.cells j)
      (J.frameTopCellEquiv i) (J.frameTopCellEquiv j) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
      apply Relation.ReflTransGen.tail ih
      obtain ⟨x, hxi, hxj⟩ := hstep
      exact ⟨J.map x, (J.frameTopCellEquiv_incident_iff _ x).mpr hxi,
        (J.frameTopCellEquiv_incident_iff _ x).mpr hxj⟩

/-- Actual incident root/child cells are selected by the inverse boundary
map, then transported by the literal full-cell bijection. -/
def transportedTraceGeometry (g : G.TraceGeometry) : J.transportedFrame.TraceGeometry where
  anchor := J.boundaryEquiv g.anchor
  rootCell x := J.frameTopCellEquiv (g.rootCell (J.boundaryEquiv.symm x))
  rootIncident := by
    intro x
    rw [J.frameTopCellEquiv_hull]
    exact ⟨(J.boundaryEquiv.symm x).val, g.rootIncident _, J.map.apply_symm_apply x.val⟩
  childCell i x := J.frameTopCellEquiv (g.childCell i (J.boundaryEquiv.symm x))
  childIncident := by
    intro i x
    rw [J.frameTopCellEquiv_hull]
    refine ⟨(G.child i).apply (J.boundaryEquiv.symm x).val, g.childIncident i _, ?_⟩
    exact (J.childConjugacy i _ (J.boundaryEquiv.symm x).property).trans
      (congrArg (G.child i).apply (J.map.apply_symm_apply x.val))
  cellNonempty := by
    intro j
    obtain ⟨i, rfl⟩ := J.frameTopCellEquiv.surjective j
    rw [J.frameTopCellEquiv_hull, ← J.map.image_interior]
    exact (g.cellNonempty i).image J.map
  incidenceConnected := by
    intro i j
    obtain ⟨s, rfl⟩ := J.frameTopCellEquiv.surjective i
    obtain ⟨t, rfl⟩ := J.frameTopCellEquiv.surjective j
    exact J.frame_incidencePath (g.incidenceConnected s t)

@[simp] theorem transportedTraceGeometry_anchor (g : G.TraceGeometry) :
    J.boundaryEquiv g.anchor = (J.transportedTraceGeometry g).anchor := rfl

@[simp] theorem transportedTraceGeometry_rootCell (g : G.TraceGeometry)
    (x : J.transportedFrame.Boundary) :
    (J.transportedTraceGeometry g).rootCell x =
      J.frameTopCellEquiv (g.rootCell (J.boundaryEquiv.symm x)) := rfl

@[simp] theorem transportedTraceGeometry_childCell (g : G.TraceGeometry)
    (i : Fin G.count) (x : J.transportedFrame.Boundary) :
    (J.transportedTraceGeometry g).childCell i x =
      J.frameTopCellEquiv (g.childCell i (J.boundaryEquiv.symm x)) := rfl

theorem transportedTraceGeometry_rootCell_image (g : G.TraceGeometry) (x : G.Boundary) :
    (J.transportedTraceGeometry g).rootCell (J.boundaryEquiv x) =
      J.frameTopCellEquiv (g.rootCell x) := by
  change J.frameTopCellEquiv (g.rootCell (J.boundaryEquiv.symm (J.boundaryEquiv x))) = _
  rw [J.boundaryEquiv.symm_apply_apply]

theorem transportedTraceGeometry_childCell_image (g : G.TraceGeometry)
    (i : Fin G.count) (x : G.Boundary) :
    (J.transportedTraceGeometry g).childCell i (J.boundaryEquiv x) =
      J.frameTopCellEquiv (g.childCell i x) := by
  change J.frameTopCellEquiv (g.childCell i (J.boundaryEquiv.symm (J.boundaryEquiv x))) = _
  rw [J.boundaryEquiv.symm_apply_apply]

/-- Cap connectivity is transferred separately from the trace selectors,
using the same actual image points and complete top-cell bijection. -/
theorem transportedCapConnected
    (hconn : ∀ i j : G.CapCell, Relation.ReflTransGen
      (fun i j => ∃ x, x ∈ G.capCells i ∧ x ∈ G.capCells j) i j) :
    ∀ i j : J.transportedFrame.CapCell, Relation.ReflTransGen
      (fun i j => ∃ x, x ∈ J.transportedFrame.capCells i ∧
        x ∈ J.transportedFrame.capCells j) i j := by
  have hedge {i j : G.CapCell}
      (h : ∃ x, x ∈ G.capCells i ∧ x ∈ G.capCells j) :
      ∃ x, x ∈ J.transportedFrame.capCells (J.capTopCellEquiv i) ∧
        x ∈ J.transportedFrame.capCells (J.capTopCellEquiv j) := by
    obtain ⟨x, hxi, hxj⟩ := h
    refine ⟨J.map x, ?_, ?_⟩
    · rw [J.capTopCellEquiv_hull]
      exact ⟨x, hxi, rfl⟩
    · rw [J.capTopCellEquiv_hull]
      exact ⟨x, hxj, rfl⟩
  have hpath (i j : G.CapCell) : Relation.ReflTransGen
      (fun i j => ∃ x, x ∈ J.transportedFrame.capCells i ∧
        x ∈ J.transportedFrame.capCells j) (J.capTopCellEquiv i) (J.capTopCellEquiv j) := by
    induction hconn i j with
    | refl => exact .refl
    | tail _ hstep ih => exact .tail ih (hedge hstep)
  intro i j
  obtain ⟨s, rfl⟩ := J.capTopCellEquiv.surjective i
  obtain ⟨t, rfl⟩ := J.capTopCellEquiv.surjective j
  exact hpath s t

end PiecewiseAffineFrameMap
end RitzPk.Completion
