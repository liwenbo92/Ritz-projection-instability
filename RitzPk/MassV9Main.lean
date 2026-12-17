import RitzPk.MassV9Node
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace RitzPk.FitV9.Tube.Fold
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry Set Metric Filter MeasureTheory
open RitzMain.Geometry.AffineInterpolation
open Completion Completion.Geometry Completion.Public Completion.Geometry.Prism
open QualitativeFlow.OriginalTiles
open scoped Classical Topology NNReal ContDiff
variable {d : ℕ} {O Ω : TopologicalSpace.Opens (E d)}

open QualitativeFlow PersistentReference PersistentFixed
open RitzMain.Geometry.OrderedRefinement RitzMain.Geometry.Collar
variable {R : FixedRealization Ω}

open PolynomialHistory
variable {n m : ℕ} {D O' : TopologicalSpace.Opens (E (n+1))}
  {M : BoundaryFittedMesh O'} {L : Layer D O' M m} {A : Batch D L.G}

open P18 GaugeLevel Presentation Steps
open PolynomialHistory PolynomialHistory.NodalImage PolynomialHistory.V09
variable {q N : ℕ}

attribute [local instance] ord
namespace Foot
open PolynomialHistory.Centered

theorem coincide {i : Fin A.n} {U : Steps.Tile M m} {e : (Fin (n+1)) ↪o U.face}
    {l : ℕ} {b : AffineBasis (Fin (n+2)) ℝ (E (n+1))} (hn : Nodes (L := L) A i U e l b)
    {q : ℕ} (hq : 0 < q) :
    ∃ (N : ℕ) (hN : 0 < N) (w : OrderedGridCellLabel n N hN), N = 2^l ∧
      ∀ f g : E (n+1) × ℝ → E (n+1),
        (∀ (a : BaryIndex n q) (s : ℝ),
          let x := tangent U e (faceNode (gridCellBasis N hN w.val.1 w.val.2) a)
          f (x,s) = g (x,s)) →
        QualitativeFlow.interp b q (f ∘ (A.chart i).A) =
          QualitativeFlow.interp b q (g ∘ (A.chart i).A) := by
  obtain ⟨N,hN,w,_,he,_,h⟩ := hn
  refine ⟨N,hN,w,he,?_⟩
  intro f g hg
  apply QualitativeFlow.interp_congr
  intro a
  obtain ⟨r,hr,_⟩ := h q hq a
  have hv := hg r ((A.chart i).A (latticeNode b a)).2
  dsimp only at hv
  rw [← hr] at hv
  exact hv

def AllNodes (Y : L.Start A) : Prop :=
  ∀ U : Steps.Tile M m, ∃ (i : Fin A.n) (e : (Fin (n+1)) ↪o U.face),
    A.nodes i = U.nodes L.r ∧ Function.Injective (tangent U e) ∧
    (∀ l, ∀ t : Fin (State.seq Y.order l).S.mesh.n, (State.seq Y.order l).S.parent t = i →
      Nodes (L := L) A i U e l (orderedReferenceBasis (State.seq Y.order l).S.mesh (State.seq Y.order l).order t)) ∧
    ∀ {k : ℕ} {a r : ℕ → ℕ} {raw : ℕ → RawSubdivision A.fixed}, Recorded Y.I k a r raw →
      ∀ j, ∀ t : Fin (raw j).mesh.n, (raw j).parent t = i →
        ∃ P : Order (raw j).mesh, Nodes (L := L) A i U e (Y.offset+r j) (orderedReferenceBasis (raw j).mesh P t)

theorem all_nodes (Y : L.Start A) : AllNodes Y := by
  intro U
  obtain ⟨i,hi⟩ := indexed Y U
  let e' : (Fin (n+1)) ↪o U.face := Finset.univ.orderEmbOfFin (by
    rw [Finset.card_univ,Fintype.card_coe,U.dim])
  have hp : U.pivot ∈ range e' := by
    rw [show range e' = (Finset.univ : Finset U.face) from Finset.range_orderEmbOfFin _ _]
    exact Finset.mem_univ _
  obtain ⟨p,he⟩ := hp
  refine ⟨i,e',hi,nondegenerate e',fun l t ht => nodes Y hi he ht (State.direct Y.order l t),?_⟩
  intro k a r raw h j t ht
  obtain ⟨P,hP⟩ := h.exterior Y.roots j
  refine ⟨P,nodes Y hi he ht (hP t ?_)⟩
  rw [ht,Y.parent]
  intro h'
  rw [h'] at hi
  obtain ⟨x,hx⟩ := A.fixed.mesh.interiorsNonempty Y.host
  have hc : (A.fixed.mesh.T Y.host).cell = L.chart '' U.cell L.r :=
    (A.chart Y.host).cell.trans ((congrArg (fun s => L.G '' convexHull ℝ s) hi).trans
      (L.stair_cell U))
  exact disjoint_left.mp (Y.excluded U) (interior_subset hx) (hc.subset (interior_subset hx))

end Foot
theorem plain_nodes (hd : 2 ≤ n+1) (hb : Bornology.IsBounded (D : Set (E (n+1))))
    (hn : (D : Set (E (n+1))).Nonempty)
    (hl : HasOneSidedLipschitzBoundary (D : Set (E (n+1)))) :
    ∃ (X : Base D) (O : TopologicalSpace.Opens (E (n+1)))
      (R : Row (innerDomain X.B) O 1) (i : ℕ) (J : Join X (R.Y i))
      (H : AffineHierarchy (R.Y i).domain (Plain.core (R.Y i))),
      SameTopCells (R.Y i).mesh (Plain.core (R.Y i)) ∧ Plain.Assembly J H ∧
      ∀ᶠ m in atTop, Protected (H.mesh m) ∧
      ∃ L : Layer D (R.Y i).domain (H.mesh m) m,
        L.r = depth X ∧ L.chart = J.prismMap (actual X) ∧ ∃ (A : Batch D L.G) (Y : L.Start A), Y.Insertions ∧ Foot.Projected Y ∧ Foot.AllNodes Y ∧
          ∀ {K : ℝ≥0} (Z : Height X K), Lifted Y Z (move J.T Z) (J.prismMap Z) := by
  obtain ⟨X,O,R,i,J,H,hs,ha,h⟩ := plain hd hb hn hl
  refine ⟨X,O,R,i,J,H,hs,ha,?_⟩
  filter_upwards [h] with m hm
  obtain ⟨hp,L,hr,hc,_⟩ := hm
  obtain ⟨A,⟨Y⟩⟩ := L.begin_grid (by omega) hp
  exact ⟨hp,L,hr,hc,A,Y,Y.insertions hd,Foot.projected_grid Y,Foot.all_nodes Y,
    fun Z => lifted (join_motion J Y hc Z)⟩

theorem mixed_nodes (hd : 2 ≤ n+1) (hq : 1 ≤ q) (B : Data D q N) (hh : B.HolderBelowOne) :
    ∃ X : Base D, ∀ ε : ℝ, 0 < ε →
      ∃ (Y : (projected X B).Flattening) (R : ResolvedDomain Y.D Y.tests)
        (J : Weld X B Y) (H : AffineHierarchy Y.D R.mesh),
        (∀ x, ‖Y.F.symm x - x‖ ≤ ε) ∧
        (∀ x y, dist (Y.F.symm x-x) (Y.F.symm y-y) ≤ ε * dist x y) ∧
        Assembly J R H ∧
        (∀ u ∈ carrier B.facets, J.prismMap (actual X) (val Y.P u,0) = B.β u) ∧
        ∀ᶠ m in atTop, Protected (H.mesh m) ∧
        ∃ L : Layer D Y.D (H.mesh m) m,
          L.r = depth X ∧ L.chart = J.prismMap (actual X) ∧ ∃ (A : Batch D L.G) (Y : L.Start A), Y.Insertions ∧ Foot.Projected Y ∧ Foot.AllNodes Y ∧
          ∀ {K : ℝ≥0} (Z : Height X K), Lifted Y Z (move J.T Z) (J.prismMap Z) := by
  obtain ⟨X,hX⟩ := mixed hd hq B hh
  refine ⟨X,?_⟩
  intro ε hε
  obtain ⟨Y,R,J,H,h₁,h₂,ha,h₃,h⟩ := hX ε hε
  refine ⟨Y,R,J,H,h₁,h₂,ha,h₃,?_⟩
  filter_upwards [h] with m hm
  obtain ⟨hp,L,hr,hc,_⟩ := hm
  obtain ⟨A,⟨Z⟩⟩ := L.begin_grid (by omega) hp
  exact ⟨hp,L,hr,hc,A,Z,Z.insertions hd,Foot.projected_grid Z,Foot.all_nodes Z,
    fun H => lifted (weld_motion J Z hc H)⟩
end RitzPk.FitV9.Tube.Fold
end
