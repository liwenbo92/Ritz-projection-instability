import RitzPk.Completion.Public.StaircaseMetric
import RitzPk.Completion.Public.CollarAssembly

/-!
# An actual tile carried by one normalized product simplex
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.FixedFlowHeight.SurfaceFacet
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric
open RitzPk.Completion.Geometry RitzPk.Completion.Geometry.Prism
open scoped NNReal Classical Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {P : FixedFlowHeight Ω} {Q : SurfaceP1Hierarchy P.proxy}
  {m : ℕ} {u : E d → ℝ} {L : ℝ≥0}
  {F : SurfaceFacet (P := P) Q m} {p : F.Idx} {j : Fin (2^m)}
  {b : AffineBasis (Fin (d+1)) ℝ (E d)} {X : Tile d}

structure Models (F : SurfaceFacet (P := P) Q m) (u : E d → ℝ) (j : Fin (2^m))
    (p : F.Idx) (b : AffineBasis (Fin (d+1)) ℝ (E d)) (X : Tile d) : Prop where
  basis : X.basis = b
  eq : EqOn X.T.forward (F.chart u j ∘ F.param p b) (convexHull ℝ (range b))

theorem Models.ref_eq (h : F.Models u j p b X) : X.T.refCell = convexHull ℝ (range b) := by
  rw [← X.hull,h.basis]

theorem Models.cell_eq (h : F.Models u j p b X) : X.T.cell = F.carrier u j p := by
  have he : X.T.cell = X.T.forward '' X.T.refCell := by
    apply Subset.antisymm
    · intro x hx
      exact ⟨X.T.inverse x,X.T.mapsInverse hx,X.T.rightInverse hx⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact X.T.mapsForward hx
  rw [he,h.ref_eq,Set.image_congr h.eq,image_comp,F.param_image] <;> rfl

end RitzPk.Completion.Public.FixedFlowHeight.SurfaceFacet
