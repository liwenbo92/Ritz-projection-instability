import RitzPk.FoldV9State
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

namespace Layer
variable {M : BoundaryFittedMesh O} {m : ℕ} (L : Layer Ω O M m)

local instance ord : LinearOrder (E d) := Steps.ord

def label (x : E d) : (E d ×ₗ ℝ) :=
  if h : ∃ z ∈ L.band, L.chart z = x then toLex (h.choose.1,-h.choose.2) else toLex (0,0)

theorem lab {z : (E d × ℝ)} (hz : z ∈ L.band) :
    L.label (L.chart z) = toLex (z.1,-z.2) := by
  have h : ∃ w ∈ L.band, L.chart w = L.chart z := ⟨z,hz,rfl⟩
  rw [label,dif_pos h,L.inj h.choose_spec.1 hz h.choose_spec.2]

open RitzMain.Geometry.AffineInterpolation

def Columns (R : FixedRealization Ω) (P : Order R.mesh) :=
  ∀ i a b, L.label (FixedChart.physicalVertex R.mesh i a) <
    L.label (FixedChart.physicalVertex R.mesh i b) →
      P.rank (FixedChart.physicalVertex R.mesh i a) < P.rank (FixedChart.physicalVertex R.mesh i b)

theorem sort (R : FixedRealization Ω) : ∃ P, L.Columns R P := by
  let U := finiteVertexUnion (FixedChart.physicalVertex R.mesh)
  let S := fun x => U.filter (fun y => L.label y < L.label x)
  obtain ⟨P,hP⟩ := refine_rank R.mesh (fun x => (S x).card)
  refine ⟨P,fun i a b h => hP i a b (Finset.card_lt_card ?_)⟩
  constructor
  · intro x hx
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨h₁,lt_trans h₂ h⟩
  intro h'
  have hx := h' (Finset.mem_filter.mpr ⟨mem_finiteVertexUnion _ i a,h⟩)
  exact lt_irrefl _ (Finset.mem_filter.mp hx).2

structure Start (A : Batch Ω L.G) where
  built : L.Built A
  order : Order A.fixed.mesh
  columns : L.Columns A.fixed order
  host : Fin A.fixed.mesh.n
  inside : (A.fixed.mesh.T host).cell ⊆ (O : Set (E d))
  affine : A.fixed.mesh.WholeMapAffine host
  I : Grid.InitialReservoir A.fixed
  offset : ℕ
  parent : I.subdivision.parent I.cell = host
  ancestry : ∀ i, Chain (orderedReferenceBasis A.fixed.mesh order (I.subdivision.parent i)) offset
    (orderedReferenceBasis I.subdivision.mesh I.order i)

theorem begin_grid (hd : 0 < d) (hp : Steps.Protected M) : ∃ A, Nonempty (L.Start A) := by
  obtain ⟨A,hA⟩ := L.build
  obtain ⟨s,hs⟩ := hp
  obtain ⟨i,hi,ha⟩ := hA.affine s
  obtain ⟨P,hP⟩ := L.sort A.fixed
  obtain ⟨I,l,he,h⟩ := initial_dyadic hd A.fixed P i
  exact ⟨A,⟨⟨hA,P,hP,i,hi.subset.trans hs,ha,I,l,he,h⟩⟩⟩

end Layer
end RitzPk.FitV9.Tube.Fold
end
