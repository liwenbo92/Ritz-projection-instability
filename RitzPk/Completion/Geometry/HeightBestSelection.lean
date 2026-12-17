import RitzPk.Completion.Geometry.HeightErrorRates

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry
open RitzMain.Analysis.Sobolev Set Filter Metric
open scoped Topology

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}

theorem heightScale_tendsto_zero : Tendsto heightScale atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

end RitzPk.Completion.Geometry
