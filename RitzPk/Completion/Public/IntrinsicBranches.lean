import RitzPk.Completion.Public.IntrinsicHostLocalization
import RitzPk.Completion.Public.IntrinsicReplacementGeometry
import RitzPk.Completion.Geometry.IntrinsicOpenImage

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev

variable {d : ℕ}

structure IntrinsicPartition (Ω : TopologicalSpace.Opens (E d)) where
  mesh : MappedMesh Ω
  chartBiLipschitz : ∀ i, ∃ L : ℝ, ClosedCellBiLipschitz (mesh.T i) L

end RitzPk.Completion.Public
