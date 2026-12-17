import RitzPk.Completion.Geometry.PersistentFixedRaw
import RitzPk.Completion.Geometry.PersistentReferenceInterior
import RitzPk.Completion.Geometry.FixedChartTopology
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.CutSimultaneous
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection Set Filter
open PersistentReference PersistentFixed
open scoped ENNReal Distributions Topology

variable {d k : ℕ} {D : TopologicalSpace.Opens (E d)} {R : FixedRealization D}
theorem in_original_interior (I : Grid.InitialReservoir R) :
    I.support ⊆ interior (R.mesh.T (I.subdivision.parent I.cell)).cell := by
  change (I.subdivision.mesh.T I.cell).cell ⊆ _
  rw [← I.subdivision.original_image I.cell]
  rintro x ⟨ξ,hξ,rfl⟩
  exact FixedChart.maps_referenceInterior R.mesh R.faceToFace R.boundaryFitted
    (I.subdivision.parent I.cell) (I.reference_inside hξ)

end RitzPk.Completion.Geometry.CutSimultaneous
