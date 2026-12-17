import RitzPk.IntrinsicCell
import RitzPk.IntrinsicNodalAssembly

/-!
# Cell estimates for the intrinsic Sobolev intersection
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.IntrinsicApproximation
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open RitzMain.Geometry.AffineInterpolation Set Metric MeasureTheory Filter
open Public CompatibleNodal Geometry.ExceptionalClusters
open scoped Classical BigOperators NNReal ENNReal Distributions Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

theorem affine_error (R : Frame Ω)
    (i : Fin R.mesh.n) (ha : R.mesh.WholeMapAffine i)
    {Γ : ℝ≥0} (hshape : R.mesh.ShapeBound Γ) {f : E d → ℝ}
    (hf : Differentiable ℝ f) {C : ℝ≥0} (hC : LipschitzWith C (fderiv ℝ f))
    {H : ℝ} (hdiam : diam (R.mesh.T i).cell ≤ H) :
    ∀ᵐ x ∂volume.restrict (R.mesh.T i).cell,
      ‖gradient (interpolant R.mesh f) x-gradient f x‖ ≤
        ((d+1 : ℕ) : ℝ)*(Γ : ℝ)*(C : ℝ)*H := by
  filter_upwards [ae_cell_interior R i] with x hx
  have hloc := physicalOnAffine R i ha f hx
  have h := Public.IntrinsicNodal.cell_derivative_error R.mesh i ha hshape hf hC hdiam
    (interior_subset hx)
  simpa only [gradient,← map_sub,LinearIsometryEquiv.norm_map,hloc.fderiv_eq] using h

theorem ae_affine_gradient_norm (R : Frame Ω) (i : Fin R.mesh.n)
    (ha : R.mesh.WholeMapAffine i) {Γ L : ℝ≥0} (hshape : R.mesh.ShapeBound Γ)
    {f : E d → ℝ} (hf : LipschitzWith L f) :
    ∀ᵐ x ∂volume.restrict (R.mesh.T i).cell,
      ‖gradient (CompatibleNodal.interpolant R.mesh f) x‖ ≤
        ((d+1 : ℕ) : ℝ)*(Γ : ℝ)*(L : ℝ) := by
  filter_upwards [ae_cell_interior R i] with x hx
  have hloc := physicalOnAffine R i ha f hx
  simpa only [gradient,LinearIsometryEquiv.norm_map,hloc.fderiv_eq] using
    ShrinkingBalls.affine_piece_derivative_le R.mesh i ha hshape hf x

theorem ae_affine_gradient_perturbation (R : Frame Ω) (i : Fin R.mesh.n)
    (ha : R.mesh.WholeMapAffine i) {Γ : ℝ≥0} (hshape : R.mesh.ShapeBound Γ)
    (f g : E d → ℝ) {D : ℝ} (hD : 0 ≤ D)
    (hdata : ∀ a, ‖g (physicalVertex R.mesh i a)-f (physicalVertex R.mesh i a)‖ ≤
      D*diam (R.mesh.T i).cell) :
    ∀ᵐ x ∂volume.restrict (R.mesh.T i).cell,
      ‖gradient (CompatibleNodal.interpolant R.mesh g) x-
        gradient (CompatibleNodal.interpolant R.mesh f) x‖ ≤ ((d+1 : ℕ) : ℝ)*(Γ : ℝ)*D := by
  filter_upwards [ae_cell_interior R i] with x hx
  have hloc (q : E d → ℝ) := physicalOnAffine R i ha q hx
  simpa only [gradient,← map_sub,LinearIsometryEquiv.norm_map,
    (hloc g).fderiv_eq,(hloc f).fderiv_eq] using
      ExceptionalClusterNodal.affine_derivative_perturbation R.mesh i ha hshape f g hD hdata x

end RitzPk.Completion.IntrinsicApproximation
