import RitzPk.ResolutionBoundary

noncomputable section
set_option autoImplicit false
namespace RitzPk.Resolution
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open Completion Completion.Public Completion.Geometry Completion.Geometry.SuppliedFamily
open Completion.Geometry.SuppliedNormalized Set MeasureTheory Metric
open scoped Classical ENNReal Distributions Topology NNReal

variable {d k : ℕ} {Q D : TopologicalSpace.Opens (E d)}

def scale (d : ℕ) (δ : ℝ) : ℝ := δ^(((d:ℝ)-2)/2)

theorem scale_sq (hd : 2 ≤ d) {δ : ℝ} (hδ : 0 ≤ δ) : (scale d δ)^2 = δ^(d-2) := by
  rw [scale,← Real.rpow_mul_natCast hδ,← Real.rpow_natCast, Nat.cast_sub hd]
  push_cast
  congr 1
  ring

end RitzPk.Resolution
