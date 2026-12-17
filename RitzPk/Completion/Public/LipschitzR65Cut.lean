import RitzPk.Completion.Public.LipschitzR65Column
import RitzPk.Completion.Public.QualitativeR64Assembly

/-! A labelled cell of an actual ordered raw grid, with all binary vertex
times retained. Rank compatibility is needed only at the original level. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.Annular
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric
open RitzMain.Geometry.OrderedRefinement RitzMain.Geometry.AffineInterpolation
open RitzPk.Completion.Geometry FixedFlowHeight QualitativeFlow PersistentReference
open scoped NNReal Classical Topology

variable {d m : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {P : FixedFlowHeight Ω} {Q : SurfaceP1Hierarchy P.proxy}

local notation "β₀" => FixedGrid.canonicalBasis d
local notation "Δ" => affineBasisHull (FixedGrid.canonicalBasis d)

structure Cut (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy) (m : ℕ) where
  F : SurfaceFacet (P := P) Q m
  p : PrismMap F β₀
  j : Fin (2^m)
  pivot : Fin d
  time : ∀ i, (p.param (β₀ i)).2 = if pivot.val < i.val then 0 else 1

namespace Cut
variable (c : Cut P Q m)

def place (x : E d) := c.F.place c.j (c.p.param x)
def carrier := c.place '' Δ
def chart (x : E d) := P.normalizedFlow P.height (c.place x)
def Represents (b : AffineBasis (Fin (d+1)) ℝ (E d)) (f : E d → E d) : Prop :=
  EqOn f (c.chart ∘ nodal b β₀) (affineBasisHull b)

theorem layer {x : E d} (hx : x ∈ Δ) : c.place x ∈ P.normalizedLayer m c.j :=
  c.F.layer c.j (c.p.maps hx)

theorem inside {x : E d} (hx : x ∈ Δ) : c.place x ∈ P.normalizedCylinder :=
  P.normalized_layer_subset m c.j (c.layer hx)

theorem map_basis (b : AffineBasis (Fin (d+1)) ℝ (E d)) :
    nodal b β₀ '' affineBasisHull b = Δ := by
  rw [affineBasisHull,AffineMap.image_convexHull,← range_comp,
    show nodal b β₀ ∘ b = β₀ from funext (nodal_vertex _ _)]
  <;> rfl

theorem mapped (b : AffineBasis (Fin (d+1)) ℝ (E d)) :
    MapsTo (nodal b β₀) (affineBasisHull b) Δ :=
  by
    intro x hx
    rw [← map_basis b]
    exact mem_image_of_mem _ hx

end Cut

/-- Finite physical realization providing all of the columns at this
level. The core is irrelevant to the scalar interpolation. -/
structure Cutting (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy) (m : ℕ) where
  R : FixedRealization Ω
  O : Order R.mesh
  n : ℕ
  c : Fin n → Cut P Q m
  cell : ∀ i, ∃ w, (c i).Represents (orderedReferenceBasis R.mesh O w) (R.mesh.T w).forward
  cover : P.normalizedCylinder ⊆ ⋃ i, (c i).carrier

end RitzPk.Completion.Public.Annular
