import RitzPk.Completion.Core.CompatibleNodalError

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.CompatibleNodal
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric MeasureTheory Filter
open scoped NNReal

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

theorem inverse_lipschitzOn_of_normalized_lower
    (M : MappedMesh Ω) (i : Fin M.n) {L : ℝ} (hL : 0<L)
    (hdiam : 0<diam (M.T i).cell)
    (hlower : ∀ x∈(M.T i).refCell, ∀ y∈(M.T i).refCell,
      (diam (M.T i).cell/L)*dist x y≤dist ((M.T i).forward x) ((M.T i).forward y)) :
    LipschitzOnWith (Real.toNNReal (L/diam (M.T i).cell))
      (M.T i).inverse (M.T i).cell := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [Real.coe_toNNReal _ (div_nonneg hL.le hdiam.le)]
  have h := hlower _ ((M.T i).mapsInverse hx) _ ((M.T i).mapsInverse hy)
  rw [(M.T i).rightInverse hx,(M.T i).rightInverse hy] at h
  have h' : dist ((M.T i).inverse x) ((M.T i).inverse y)≤
      dist x y/(diam (M.T i).cell/L) :=
    (le_div_iff₀ (div_pos hdiam hL)).mpr (by simpa only [mul_comm] using h)
  convert h' using 1 <;> field_simp [hL.ne',hdiam.ne'] <;> ring

theorem ae_normalized_inverse_derivative
    (R : FixedRealization Ω) (i : Fin R.mesh.n) {L : ℝ} (hL : 0<L)
    (hdiam : 0<diam (R.mesh.T i).cell)
    (hlower : ∀ x∈(R.mesh.T i).refCell, ∀ y∈(R.mesh.T i).refCell,
      (diam (R.mesh.T i).cell/L)*dist x y≤
        dist ((R.mesh.T i).forward x) ((R.mesh.T i).forward y)) :
    ∀ᵐ x ∂volume.restrict (R.mesh.T i).cell,
      diam (R.mesh.T i).cell*‖fderiv ℝ (R.mesh.T i).inverse x‖≤L := by
  have hLip := inverse_lipschitzOn_of_normalized_lower R.mesh i hL hdiam hlower
  filter_upwards [ae_inverse_differentiable R i,ae_cell_interior R i] with x hdiff hx
  have h := hdiff.hasFDerivAt.le_of_lipschitzOn
    (mem_interior_iff_mem_nhds.mp hx) hLip
  rw [Real.coe_toNNReal _ (div_nonneg hL.le hdiam.le)] at h
  have h' := (le_div_iff₀ hdiam).mp h
  simpa only [mul_comm] using h'

end RitzPk.Completion.CompatibleNodal
