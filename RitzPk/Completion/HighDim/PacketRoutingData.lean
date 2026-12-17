import RitzPk.Completion.HighDim.PacketPlacement
import RitzPk.Completion.HighDim.PacketRootRoutes

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.HighDim
open RitzMain.Analysis.Sobolev Set MeasureTheory
open scoped BigOperators ENNReal

variable {d k : ℕ} (p : PacketParameters d k)

structure PacketGeometry where
  parent : TopologicalSpace.Opens (E d)
  parent_eq : (parent : Set (E d)) = p.parentSet
  parentNonempty : (parent : Set (E d)).Nonempty
  parentBounded : Bornology.IsBounded (parent : Set (E d))
  child : Fin p.childCount → ChildSimilarity d
  childRatio : ∀ i, (child i).ratio = p.ratio
  childRotation : ∀ i x, (child i).rotation x = p.rotationFormula x
  childTranslation : ∀ i, (child i).translation = p.childCenter i
  childInterior : ∀ i, (child i).apply '' closure (parent : Set (E d)) ⊆ parent
  childDisjoint : Pairwise (fun i j => Disjoint
    ((child i).apply '' closure (parent : Set (E d)))
    ((child j).apply '' closure (parent : Set (E d))))
  frame : TopologicalSpace.Opens (E d)
  frame_eq : (frame : Set (E d)) = (parent : Set (E d)) \
    ⋃ i, (child i).apply '' closure (parent : Set (E d))
  frameConnected : IsConnected (frame : Set (E d))
  portBoundary : ∀ i, p.port i ⊆ frontier (parent : Set (E d))

/-- The integer choice is already fixed. This leaf proves the explicit
coordinate inequalities, actual Euclidean similarities and the repaired
notch detour; it cannot choose a different surrogate parent. -/
theorem packetGeometry_exists : Nonempty (PacketGeometry p) := by
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, d = n+2 := ⟨d-2,by have := p.dimension; omega⟩
  let parent : TopologicalSpace.Opens (E (n+2)) := ⟨p.parentSet,p.parent_isOpen⟩
  let frame : TopologicalSpace.Opens (E (n+2)) := ⟨p.placedFrameSet,p.placedFrame_isOpen⟩
  refine ⟨{
    parent := parent
    parent_eq := rfl
    parentNonempty := p.parent_nonempty
    parentBounded := p.parent_bounded
    child := p.placedChild
    childRatio := p.placedChild_ratio
    childRotation := p.placedChild_rotation
    childTranslation := p.placedChild_translation
    childInterior := p.placedChild_interior
    childDisjoint := p.placedChild_disjoint
    frame := frame
    frame_eq := rfl
    frameConnected := p.placedFrame_connected
    portBoundary := p.placed_port_boundary }⟩

/-- Open thin regions with complete entrance bases and
positive-volume junctions. Their whole projected closures are separated.
The frame contacts are specified literally on root and child boundaries. -/
structure RoutedNetworks (P : PacketGeometry p) where
  slabWidth : ℝ
  slabWidth_pos : 0 < slabWidth
  slabWidth_small : slabWidth < p.ratio/4
  region : Fin 3 → TopologicalSpace.Opens (E d)
  regionSubset : ∀ a, region a ≤ P.frame
  connected : ∀ a, IsConnected (region a : Set (E d))
  positiveVolume : ∀ a, 0 < volume (region a : Set (E d))
  projectedDisjoint : Pairwise (fun a b => Disjoint
    (p.tangentialProjection '' closure (region a : Set (E d)))
    (p.tangentialProjection '' closure (region b : Set (E d))))
  slab : ∀ a x, x ∈ closure (region a : Set (E d)) →
    |p.normalCoordinate x| < p.ratio*slabWidth/4
  rootContacts : ∀ a, closure (region a : Set (E d)) ∩ frontier (P.parent : Set (E d)) =
    ⋃ i : Fin 2, if rootNetwork i = a then p.port i else ∅
  childContacts : ∀ a j,
    closure (region a : Set (E d)) ∩ ((P.child j).apply '' frontier (P.parent : Set (E d))) =
      ⋃ i : Fin 2, if childNetwork (p.stage j) i = a then (P.child j).apply '' p.port i else ∅

end RitzPk.Completion.HighDim
