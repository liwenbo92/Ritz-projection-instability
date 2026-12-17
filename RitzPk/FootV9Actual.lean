import RitzPk.FootV9Project
import RitzPk.FootV9Tags
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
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
namespace Foot

open PolynomialHistory.Centered

def Tangential (U : Steps.Tile M m) (e : (Fin (n+1)) ↪o U.face)
    (i : Fin A.n) (l : ℕ) (S : RawSubdivision A.fixed) (t : Fin S.mesh.n) :=
  ∃ (N : ℕ) (hN : 0 < N) (w : OrderedGridCellLabel n N hN), N = 2^l ∧
    projection A i '' (S.mesh.T t).refCell =
      tangent U e '' convexHull ℝ (range (gridCellBasis N hN w.val.1 w.val.2)) ∧
    (S.mesh.T t).cell = L.chart '' ((A.chart i).A '' (S.mesh.T t).refCell)

theorem actual (Y : L.Start A) {U : Steps.Tile M m} {e : (Fin (n+1)) ↪o U.face} {p : (Fin (n+1))}
    (he : e p = U.pivot) {i : Fin A.n} (hi : A.nodes i = U.nodes L.r)
    {l : ℕ} {S : RawSubdivision A.fixed} {P : Order S.mesh} {t : Fin S.mesh.n}
    (ht : S.parent t = i) (h : State.Direct Y.order l S P t) :
    Tangential (A := A) U e i l S t := by
  obtain ⟨N,hN,z,hz,hb,_⟩ := h
  rw [ht] at hb
  obtain ⟨w,hw⟩ := delete Y hi he N hN z
  rw [← hb,orderedReferenceBasis_hull] at hw
  refine ⟨N,hN,w,hz,hw,?_⟩
  rw [← S.original_image,ht,image_image]
  apply image_congr
  intro x hx
  have hx' := S.referenceInto t hx
  rw [ht] at hx'
  have hy : (A.chart i).A x ∈ U.cell L.r := by
    rw [← L.stair,← hi,← (A.chart i).full]
    exact mem_image_of_mem _ hx'
  exact ((A.chart i).agrees hx').trans (L.eq (L.sub U hy))

def Projected (Y : L.Start A) : Prop :=
  ∀ U : Steps.Tile M m, ∃ (i : Fin A.n) (e : (Fin (n+1)) ↪o U.face),
    A.nodes i = U.nodes L.r ∧ Function.Injective (tangent U e) ∧
    (∀ l, ∀ t : Fin (State.seq Y.order l).S.mesh.n, (State.seq Y.order l).S.parent t = i →
      Tangential (A := A) U e i l (State.seq Y.order l).S t) ∧
    ∀ {k : ℕ} {a r : ℕ → ℕ} {raw : ℕ → RawSubdivision A.fixed}, Recorded Y.I k a r raw →
      ∀ j, ∀ t : Fin (raw j).mesh.n, (raw j).parent t = i →
        Tangential (A := A) U e i (Y.offset+r j) (raw j) t

theorem projected_grid (Y : L.Start A) : Projected Y := by
  intro U
  obtain ⟨i,hi⟩ := indexed Y U
  let e' : (Fin (n+1)) ↪o U.face := Finset.univ.orderEmbOfFin (by
    rw [Finset.card_univ,Fintype.card_coe,U.dim])
  have hp : U.pivot ∈ range e' := by
    rw [show range e' = (Finset.univ : Finset U.face) from Finset.range_orderEmbOfFin _ _]
    exact Finset.mem_univ _
  obtain ⟨p,he⟩ := hp
  refine ⟨i,e',hi,nondegenerate e',fun l t ht => actual Y he hi ht (State.direct Y.order l t),?_⟩
  intro k a r raw h j t ht
  obtain ⟨P,hP⟩ := h.exterior Y.roots j
  refine actual Y he hi ht (hP t ?_)
  rw [ht,Y.parent]
  intro h'
  rw [h'] at hi
  obtain ⟨x,hx⟩ := A.fixed.mesh.interiorsNonempty Y.host
  have hc : (A.fixed.mesh.T Y.host).cell = L.chart '' U.cell L.r :=
    (A.chart Y.host).cell.trans ((congrArg (fun s => L.G '' convexHull ℝ s) hi).trans
      (L.stair_cell U))
  exact disjoint_left.mp (Y.excluded U) (interior_subset hx) (hc.subset (interior_subset hx))

end Foot
end RitzPk.FitV9.Tube.Fold
end
