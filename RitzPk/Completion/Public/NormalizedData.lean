import RitzPk.Completion.Public.IntrinsicData

/-! Closed-cell metric and derivative data independent of any producer. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev Set Filter Metric MeasureTheory
open scoped Topology ENNReal Distributions

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- Constants for normalized actual maps. Every entry is fixed before
Lambda and nu; the sequence cannot choose new derivative constants after
inspecting the requested grading. -/
structure RegularGeometryConstants where
  (metric transport layer : ℝ)
  (forward inverse : ℕ → ℝ)
  metric_pos : 0 < metric
  transport_pos : 0 < transport
  layer_pos : 0 < layer
  forward_pos : ∀ r, 0 < forward r
  inverse_pos : ∀ r, 0 < inverse r

/-- The source's standard derivative bounds on the specified normalized
charts. Reference coordinates and actual physical diameters stay literal.
Whole-cell metric normalization is additional to physical shape. -/
structure NormalizedRegularMaps (mesh : ℕ → MappedMesh Ω) (m : ℕ)
    (G : RegularGeometryConstants) where
  forwardRegular : ∀ J i, RegularCellExtension ((mesh J).T i) m
  inverseRegular : ∀ J i, InverseRegularCellExtension ((mesh J).T i) m
  metric : ∀ J, (mesh J).MetricBounds G.metric
  jacobian : ∀ J i x, x ∈ ((mesh J).T i).refCell →
    (Metric.diam ((mesh J).T i).cell/G.metric)^d ≤
      |LinearMap.det (fderiv ℝ ((mesh J).T i).forward x).toLinearMap| ∧
    |LinearMap.det (fderiv ℝ ((mesh J).T i).forward x).toLinearMap| ≤
      (G.metric*Metric.diam ((mesh J).T i).cell)^d
  forwardBound : ∀ r, 1 ≤ r → r ≤ m → ∀ J i x,
    x ∈ ((mesh J).T i).refCell →
      ‖iteratedFDeriv ℝ r ((mesh J).T i).forward x‖ ≤
        G.forward r*(Metric.diam ((mesh J).T i).cell)^r
  inverseBound : ∀ r, 1 ≤ r → r ≤ m → ∀ J i x,
    x ∈ ((mesh J).T i).cell →
      ‖iteratedFDeriv ℝ r ((mesh J).T i).inverse x‖ ≤
        G.inverse r*(Metric.diam ((mesh J).T i).cell)^(-(r : ℝ))

/-- Hölder constants in the actual closed-cell coordinates. Their
powers are h_T^(m+alpha) forward and h_T^(-m-alpha) inverse. -/
structure NormalizedHolderMaps (mesh : ℕ → MappedMesh Ω) (m : ℕ) (α : ℝ)
    (G : RegularGeometryConstants) extends NormalizedRegularMaps mesh m G where
  forwardHolder : ∀ J i x, x ∈ ((mesh J).T i).refCell →
    ∀ y ∈ ((mesh J).T i).refCell,
      ‖iteratedFDeriv ℝ m ((mesh J).T i).forward x-
        iteratedFDeriv ℝ m ((mesh J).T i).forward y‖ ≤
        G.forward (m+1)*(Metric.diam ((mesh J).T i).cell)^((m : ℝ)+α)*dist x y^α
  inverseHolder : ∀ J i x, x ∈ ((mesh J).T i).cell →
    ∀ y ∈ ((mesh J).T i).cell,
      ‖iteratedFDeriv ℝ m ((mesh J).T i).inverse x-
        iteratedFDeriv ℝ m ((mesh J).T i).inverse y‖ ≤
        G.inverse (m+1)*(Metric.diam ((mesh J).T i).cell)^(-((m : ℝ)+α))*dist x y^α

end RitzPk.Completion.Public
