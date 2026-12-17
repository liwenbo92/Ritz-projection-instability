import RitzPk.Completion.Public.QualitativeR63Nodes
import RitzPk.Completion.Public.StaircaseMetric

/-!
# One prism simplex without a fresh vertex order

The two copies of one vertex can be in any positions. Only the first
coordinate of the affine map must take vertices to proxy vertices.
The bounds below use the physical chart of the actual proxy cell.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.QualitativeFlow
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Filter Metric
open RitzPk.Completion.Geometry FixedFlowHeight
open scoped NNReal Classical Topology

variable {d m q : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {P : FixedFlowHeight Ω} {Q : SurfaceP1Hierarchy P.proxy}

structure ProjectedMap (F : SurfaceFacet (P := P) Q m)
    (b : AffineBasis (Fin (d+1)) ℝ (E d)) where
  param : E d →ᵃ[ℝ] E d × ℝ
  maps : MapsTo param (affineBasisHull b) F.product
  index : Fin (d+1) → Fin (d+1)
  vertices : ∀ a, (param (b a)).1 = CompatibleNodal.referenceBasis (Q.mesh m) F.i (index a)

structure PrismMap (F : SurfaceFacet (P := P) Q m)
    (b : AffineBasis (Fin (d+1)) ℝ (E d)) extends ProjectedMap F b where
  high : Fin (d+1)
  low : Fin (d+1)
  duplicate : index high = index low
  upper : (param (b high)).2 = 1
  lower : (param (b low)).2 = 0
  unique : ∀ a b, a ≠ high → b ≠ high → index a = index b → a = b

namespace ProjectedMap
variable {F : SurfaceFacet (P := P) Q m} {b : AffineBasis (Fin (d+1)) ℝ (E d)}
  (p : ProjectedMap F b)

/-- This specialization preserves all earlier rank-based estimates. -/
def standard (F : SurfaceFacet (P := P) Q m) (p : F.Idx)
    (b : AffineBasis (Fin (d+1)) ℝ (E d)) (j : Fin (2^m)) : ProjectedMap F b where
  param := F.param p b
  maps := fun _ hx => F.param_mem p b hx
  index i := FixedChart.physicalVertexPermutation (Q.mesh m) F.i (F.foot p i).val
  vertices i := by
    rw [(F.endpoints p b j i).1,SurfaceFacet.base,FixedChart.orderedReferenceBasis_apply]
    rfl

def foot : E d →ᵃ[ℝ] E d := (LinearMap.fst ℝ (E d) ℝ).toAffineMap.comp p.param

theorem projected (hq : 0 < q) (a : BaryIndex d q) :
    ∃ w : BaryIndex d q, (p.param (latticeNode b a)).1 =
      latticeNode (CompatibleNodal.referenceBasis (Q.mesh m) F.i) w := by
  obtain ⟨w,hw,_⟩ := group_node hq b _ p.foot p.index p.vertices a
  exact ⟨w,hw⟩

def height (q : ℕ) (x : E d) : ℝ :=
  (FullMappedNodal.referencePiece (Q.mesh m) q P.height F.i).val (p.foot x)

theorem degree (q : ℕ) : p.height q ∈ totalDegreeSpace d q :=
  totalDegree_comp_affine (FullMappedNodal.referencePiece (Q.mesh m) q P.height F.i).property p.foot

def original (j : Fin (2^m)) (x : E d) := F.chart P.height j (p.param x)

def model (j : Fin (2^m)) (q : ℕ) (x : E d) : E d :=
  let y := F.place j (p.param x)
  P.flow (y.1,y.2 * p.height q x)

theorem model_node (j : Fin (2^m)) (hq : 0 < q) (a : BaryIndex d q) :
    p.model j q (latticeNode b a) = p.original j (latticeNode b a) := by
  obtain ⟨w,hw⟩ := p.projected hq a
  have hh : p.height q (latticeNode b a) = P.height ((F.place j (p.param (latticeNode b a))).1) := by
    change (FullMappedNodal.referencePiece (Q.mesh m) q P.height F.i).val
      (p.param (latticeNode b a)).1 = P.height
        (((Q.mesh m).T F.i).forward (p.param (latticeNode b a)).1)
    rw [hw]
    exact FullMappedNodal.referencePiece_node _ q hq _ _ w
  unfold model
  rw [hh] <;> rfl

end ProjectedMap
end RitzPk.Completion.Public.QualitativeFlow
