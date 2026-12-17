import RitzPk.FiberV9Collapse
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
namespace RitzPk.FitV9.Tube.Fold
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry Set Metric Filter MeasureTheory
open RitzMain.Geometry.AffineInterpolation
open Completion Completion.Geometry Completion.Public Completion.Geometry.Prism
open QualitativeFlow PersistentReference PersistentFixed
open RitzMain.Geometry.OrderedRefinement RitzMain.Geometry.Collar
open scoped Classical Topology NNReal ContDiff
variable {n m : ℕ} {D O : TopologicalSpace.Opens (E (n+1))}
  {M : BoundaryFittedMesh O} {L : Layer D O M m} {A : Batch D L.G}
attribute [local instance] ord
namespace Fiber
open Foot Inter FullMappedNodal PolynomialNodal

variable {i : Fin A.n} {U : Steps.Tile M m}

variable {d q : ℕ}

variable {j : ℕ} {Y : L.Start A} {t : Fin (stage Y.order j).mesh.n}
    {g : E (n+1) → ℝ}

def Vertical (L : Layer D O M m) (g : E (n+1) → ℝ) :=
    ∀ w ∈ L.band, ∀ z ∈ L.band, w.1 = z.1 → g (L.chart w) = g (L.chart z)

theorem tag (hi : A.nodes i = U.nodes L.r) (ht : (stage Y.order j).parent t = i)
    {x : E (n+1)} (hx : x ∈ ((stage Y.order j).mesh.T t).refCell) :
    (A.chart i).A x ∈ L.band ∧
    ((stage Y.order j).mesh.T t).forward x = L.chart ((A.chart i).A x) := by
  have hx' := (stage Y.order j).referenceInto t hx
  rw [ht] at hx'
  have hb : (A.chart i).A x ∈ L.band := by
    apply L.sub U
    rw [← L.stair,← hi,← (A.chart i).full]
    exact mem_image_of_mem _ hx'
  rw [(stage Y.order j).forward_eq,ht]
  exact ⟨hb,((A.chart i).agrees hx').trans (L.eq hb)⟩

theorem same (hq : 0 < q) (hvert : Vertical L g) (hi : A.nodes i = U.nodes L.r)
    (ht : (stage Y.order j).parent t = i) {x y : E (n+1)}
    (hxy : projection A i x = projection A i y) :
    (referencePiece (stage Y.order j).mesh q g t).val x =
      (referencePiece (stage Y.order j).mesh q g t).val y := by
  let e : (Fin (n+1)) ↪o U.face := Finset.univ.orderEmbOfFin (by
    rw [Finset.card_univ,Fintype.card_coe,U.dim])
  have hp : U.pivot ∈ range e := by
    rw [show range e = (Finset.univ : Finset U.face) from Finset.range_orderEmbOfFin _ _]
    exact Finset.mem_univ _
  obtain ⟨p,he⟩ := hp
  let S := stage Y.order j
  let P := (State.seq Y.order j).order
  have h : State.Direct Y.order j S P t := State.direct Y.order j t
  obtain ⟨N,hN,⟨⟨v,π⟩,had⟩,hz,hb,_⟩ := h
  rw [ht] at hb
  let b := orderedReferenceBasis A.fixed.mesh Y.order i
  let c := gridCellBasis N hN (fun j => v (p.succAbove j)) (deletePermutation p π)
  let f := (InitialStair.deletion p).toAffineMap.comp (macroReferenceInverse b)
  let B := orderedReferenceBasis S.mesh P t
  have hv : f ∘ B = deleteCoordinate p ∘ (gridCellBasis N hN v π) := by
    funext j
    unfold B
    rw [hb]
    change deleteCoordinate p (macroReferenceInverse b (macroGridCellBasis b N hN v π j)) = _
    rw [macroGridCellBasis_apply,macroReferenceInverse_map]
    rfl
  have hr : range (f ∘ B) = range c := by
    rw [hv,range_comp,deleteCoordinate_gridCellBasis_range]
  have hr' : range (f ∘ CompatibleNodal.referenceBasis S.mesh t) = range c := by
    rw [range_comp,← hr,range_comp]
    unfold B
    rw [orderedReferenceBasis_range]
    rfl
  have eq : projection A i = (tangent U e).comp f := Foot.formula Y hi he
  rw [eq] at hxy
  apply constant hq _ _ _ hr' _ _ x y (nondegenerate e hxy)
  intro a a' h'
  rw [referencePiece_node _ _ hq,referencePiece_node _ _ hq]
  have ht' (a : BaryIndex (n+1) q) := tag (Y:=Y) (j:=j) hi ht
    (x:=latticeNode (CompatibleNodal.referenceBasis S.mesh t) a)
    (by change _ ∈ (S.mesh.T t).refCell; rw [← CompatibleNodal.referenceBasis_hull]; exact latticeNode_mem _ hq _)
  unfold physicalNode
  rw [(ht' a).2,(ht' a').2]
  apply hvert _ (ht' a).1 _ (ht' a').1
  exact (DFunLike.congr_fun eq _).trans ((congrArg (tangent U e) h').trans (DFunLike.congr_fun eq _).symm)

end Fiber
end RitzPk.FitV9.Tube.Fold
end
