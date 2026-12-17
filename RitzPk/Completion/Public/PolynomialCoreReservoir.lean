import RitzPk.Completion.Core.PolynomialGeometry
import RitzPk.Completion.Public.RegularLocalization

/-! Localize the whole closed support in the given reconstruction core.
A single actual point of the selected child then witnesses intersection
with its original parent and triggers whole-chart affinity. -/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Public.PolynomialHistory.SeedGrid
open RitzMain.Analysis.Sobolev Set
open RitzPk.Completion.Geometry.PersistentReference

variable {d q : ℕ} {Ω : TopologicalSpace.Opens (E d)}

theorem core_reservoir {P : BoundaryPresentation Ω q} (hd : 0 < d)
    (R : ReconstructedBoundaryReference P) :
    ∃ I : Grid.InitialReservoir R.realization, I.support ⊆ R.core ∧
      R.realization.mesh.WholeMapAffine (I.subdivision.parent I.cell) := by
  obtain ⟨I,hI⟩ := RegularLocalization.initial_inside hd R.realization R.coreInterior R.coreInside
  have hs : I.support ⊆ R.core := hI.trans interior_subset
  refine ⟨I,hs,R.coreAffine _ ?_⟩
  obtain ⟨x,hx⟩ := I.subdivision.mesh.interiorsNonempty I.cell
  have hx' : x ∈ I.support := interior_subset hx
  exact ⟨x,I.subdivision.physical_subset I.cell hx',hs hx'⟩

end RitzPk.Completion.Public.PolynomialHistory.SeedGrid
