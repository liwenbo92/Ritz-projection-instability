import RitzPk.Seeds.PhysicalFrame

/-! Physical full-dimensional cap cells, independent of cap minimization. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.PhysicalFrameGeometry
open RitzMain.Analysis.Sobolev Set
variable {d : ℕ} (G : PhysicalFrameGeometry d)

abbrev CapCell := simplicialTopCells G.capMesh.complex
noncomputable instance capCellFintype : Fintype G.CapCell :=
  (simplicialTopCells_finite _ G.capMesh.finite_faces).fintype
abbrev capCells := simplicialTopCellHull G.capMesh.complex
end RitzPk.PhysicalFrameGeometry
