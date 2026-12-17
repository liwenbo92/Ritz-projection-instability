import RitzPk.Completion.HighDim.PacketFinalTrial
import RitzPk.Completion.HighDim.NetworkTopCells
import RitzPk.Completion.HighDim.Material

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.HighDim
open Set RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open RitzPk.PacketPacking
open scoped Classical

namespace PreparedPacketShear
variable {n k : ℕ} {p : PacketParameters (n+2) k} {G : PacketGeometry p}
  (S : PreparedPacketShear G) (C : CompletedPacketCollar S.mesh)

def enclosingVertices (i : Fin ((n+2)+1)) : E (n+2) :=
  (coordHomeomorph n).symm (C.enclosure.basis i)

theorem enclosingVertices_independent : AffineIndependent ℝ (S.enclosingVertices C) :=
  C.enclosure.basis.ind.map' (coordLinearEquiv n).symm.toAffineMap
    (coordLinearEquiv n).symm.injective

theorem physicalOuter_hull :
    closure ((S.physicalGeometry C).outer : Set (E (n+2)))=
      convexHull ℝ (range (S.enclosingVertices C)) := by
  change closure ((coordHomeomorph n).symm ''
    interior (convexHull ℝ (range C.enclosure.basis)))=_
  rw [← (coordHomeomorph n).symm.image_closure,C.enclosure.outer_closure_interior]
  change (coordLinearEquiv n).symm.toAffineMap '' convexHull ℝ (range C.enclosure.basis)=_
  rw [(coordLinearEquiv n).symm.toAffineMap.image_convexHull]
  congr 1
  ext x
  constructor
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨i,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨C.enclosure.basis i,⟨i,rfl⟩,rfl⟩

theorem physicalOuter_actual :
    ((S.physicalGeometry C).outer : Set (E (n+2)))=
      interior (closure ((S.physicalGeometry C).outer : Set (E (n+2)))) := by
  change (coordHomeomorph n).symm '' interior (convexHull ℝ (range C.enclosure.basis))=
    interior (closure ((coordHomeomorph n).symm ''
      interior (convexHull ℝ (range C.enclosure.basis))))
  rw [← (coordHomeomorph n).symm.image_closure,C.enclosure.outer_closure_interior,
    ← (coordHomeomorph n).symm.image_interior]

/-- Every field is on the same actual final geometry.  In particular
the all-degree trial has not been replaced by port values, and the
network carrier is the full union of selected ambient top cells. -/
def material : MaterialGeometry (n+2) k p where
  G := S.physicalGeometry C
  g := S.traceGeometry C
  parent_eq := G.parent_eq
  count_eq := rfl
  childRatio := G.childRatio
  childRotation := G.childRotation
  childTranslation := G.childTranslation
  compactCells := fun i => simplicialTopCellHull_isCompact S.frameMesh.complex i
  gate := S.traceGate C
  finiteGauge := S.physicalGauge_finite C
  finiteTrace := S.physicalTrace_finite C
  slabWidth := routingSlabWidth p.M
  slabWidth_pos := S.canonicalRouted.slabWidth_pos
  slabWidth_small := S.canonicalRouted.slabWidth_small
  network := S.canonicalNetworks.selectedCells
  networkNonempty := S.canonicalNetworks.selectedCells_nonempty
  thinSlab := fun a i hi x hx => S.canonicalNetworks.selectedCells_slab a hi hx
  networkDisjoint := S.canonicalNetworks.selectedCells_disjoint
  networkInteriorConnected := S.canonicalNetworks.selectedCells_connected
  portBoundary := G.portBoundary
  networkRootContacts := S.canonicalNetworks.selectedCells_rootContacts
  networkChildContacts := S.canonicalNetworks.selectedCells_childContacts
  fullProjection := S.canonicalNetworks.selectedCells_fullProjection S.facetProjection
  trial := S.finalTrial C
  trialProfile := S.finalTrialProfile C
  trialTangential := fun i x hx hs => S.finalTrial_tangential C i hx hs
  trialRoot := S.finalTrial_root C
  trialChildren := S.finalTrial_children C
  capConnected := S.cap_incidence_connected C
  outerVertices := S.enclosingVertices C
  outerIndependent := S.enclosingVertices_independent C
  outerHull := S.physicalOuter_hull C
  outerActual := S.physicalOuter_actual C

@[simp] theorem material_width : (S.material C).slabWidth=S.canonicalRouted.slabWidth := rfl

theorem material_region (a : Fin 3) :
    interior (⋃ i ∈ (S.material C).network a,(S.material C).G.cells i)=
      (S.canonicalRouted.region a : Set (E (n+2))) :=
  S.canonicalNetworks.selectedCells_interior a

end PreparedPacketShear
end RitzPk.Completion.HighDim
