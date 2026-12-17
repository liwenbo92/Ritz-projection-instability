import RitzPk.Completion.Core.Domains
import RitzMain.Geometry.OneSidedDomain

/-! Initial regular charts, inverse charts and a whole affine host.
These data can be checked independently of moving-family producers. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric
open scoped Topology
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- One actual affine reservoir in a fixed realization. The compact
set has nonempty interior and lies inside a literal affine host cell. -/
structure AffineRealizationReservoir (R : FixedRealization Ω) where
  reservoir : Set (E d)
  compact : IsCompact reservoir
  interior_nonempty : (interior reservoir).Nonempty
  inside : reservoir ⊆ (Ω : Set (E d))
  host : Fin R.mesh.n
  affine : R.mesh.WholeMapAffine host
  hostInside : reservoir ⊆ interior (R.mesh.T host).cell

/-- A genuine inverse extension through the physical closed cell. It is
not inferred from a merely a.e. inverse representative. -/
structure InverseRegularCellExtension (T : MappedCell d) (m : ℕ) where
  neighborhood : Set (E d)
  neighborhood_open : IsOpen neighborhood
  contains : T.cell ⊆ neighborhood
  regular : ContDiffOn ℝ m T.inverse neighborhood

/-- Intrinsic smoothness means one genuinely smooth local graph at each
boundary point, not independently selected finite-order charts. -/
def HasOneSidedSmoothBoundary (U : Set (E d)) : Prop :=
  ∀ z ∈ frontier U, ∃ G : BoundaryGraph U z,
    ContDiffOn ℝ (↑(⊤ : ℕ∞)) G.height (ball 0 G.radius)

structure SmoothCellGeometry (T : MappedCell d) where
  forward : RegularCellExtension T 1
  forwardSmooth : ContDiffOn ℝ (↑(⊤ : ℕ∞)) T.forward forward.neighborhood
  inverse : InverseRegularCellExtension T 1
  inverseSmooth : ContDiffOn ℝ (↑(⊤ : ℕ∞)) T.inverse inverse.neighborhood

namespace SmoothCellGeometry
variable {T : MappedCell d} (S : SmoothCellGeometry T)

def forwardAtOrder (m : ℕ) : RegularCellExtension T m where
  neighborhood := S.forward.neighborhood
  neighborhood_open := S.forward.neighborhood_open
  contains := S.forward.contains
  regular := S.forwardSmooth.of_le (WithTop.coe_le_coe.mpr (le_top : (m : ℕ∞) ≤ ⊤))
  nonsingular := S.forward.nonsingular

def inverseAtOrder (m : ℕ) : InverseRegularCellExtension T m where
  neighborhood := S.inverse.neighborhood
  neighborhood_open := S.inverse.neighborhood_open
  contains := S.inverse.contains
  regular := S.inverseSmooth.of_le (WithTop.coe_le_coe.mpr (le_top : (m : ℕ∞) ≤ ⊤))

end SmoothCellGeometry

/-- One fixed smooth physical presentation, before every solution degree
and every grading pair. -/
structure SmoothBoundaryPresentation (Ω : TopologicalSpace.Opens (E d)) where
  realization : BoundaryRegularRealization Ω 1
  core : AffineRealizationReservoir realization.toRegularRealization.toFixedRealization
  smooth : ∀ i, SmoothCellGeometry (realization.mesh.T i)

end RitzPk.Completion.Public
