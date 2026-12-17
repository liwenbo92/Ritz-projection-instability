import RitzPk.SphereV9Incident
import RitzPk.RouteV9Main
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace RitzPk.FitV9.Tube.Fold
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry Set Metric Filter MeasureTheory
open RitzMain.Geometry.AffineInterpolation
open Completion Completion.Geometry Completion.Public Completion.Geometry.Prism
open QualitativeFlow.OriginalTiles
open scoped Classical Topology NNReal ContDiff
variable {d : ℕ} {O Ω : TopologicalSpace.Opens (E d)}

open QualitativeFlow PersistentReference PersistentFixed
open RitzMain.Geometry.OrderedRefinement RitzMain.Geometry.Collar
variable {R : FixedRealization Ω}

open PolynomialHistory
variable {n m : ℕ} {D O' : TopologicalSpace.Opens (E (n+1))}
  {M : BoundaryFittedMesh O'} {L : Layer D O' M m} {A : Batch D L.G}

open P18 GaugeLevel Presentation Steps
open PolynomialHistory PolynomialHistory.NodalImage PolynomialHistory.V09
variable {q N : ℕ}

open RitzPk.FitV9.Closed
namespace Route

open AffineExpressions Completion.HighDim.SourceRelative
variable {P : BoundaryPresentation Ω q} {B : Data Ω q N}

attribute [local instance] ord
open Geometry.Staircase

open Refinement
variable {P₀ : BoundaryPresentation D q} {f : E (n+1) → E (n+1)}

open RitzPk.FitV9.Linked

open RitzPk.FitV9.Shell.Radial
theorem shell (hd : 3 ≤ n+1) (hq : 1 ≤ q) :
    let D := Shell.region (n+1)
    let B₀ := data (n+1) q
    let I := incident (n+1) hq
    B₀.HolderBelowOne ∧ I.pieces = seams (n+1) ∧ I.pieces.Nonempty ∧ I.pieces ⊂ B₀.skeleton ∧
    ∃ (Z : B₀.Flattening) (R₁ : ResolvedDomain Z.D Z.tests) (T : ResolvedDomain.FacetTable R₁.mesh),
      let P := Z.presentation R₁ T
      let F := Z.refinement R₁ T
      (∀ σ ∈ B₀.facets,
        (face σ = ⋃ i, ⋃ (_ : (F.part i).σ = σ), (F.part i).label '' refFace P i) ∧
        (B₀.β '' face σ = ⋃ i, ⋃ (_ : (F.part i).σ = σ), physFace P i)) ∧
      P.HolderBelowOne ∧ ∃ W : P.MixedJoins q, W.selected = B₀.β '' carrier I.pieces ∧
      ∃ X : Base D, ∀ ε : ℝ, 0 < ε →
      ∃ (Y : (projected X B₀).Flattening) (R : ResolvedDomain Y.D Y.tests)
        (J : Weld X B₀ Y) (H : AffineHierarchy Y.D R.mesh),
        (∀ x, ‖Y.F.symm x - x‖ ≤ ε) ∧
        (∀ x y, dist (Y.F.symm x-x) (Y.F.symm y-y) ≤ ε * dist x y) ∧
        Assembly J R H ∧
        ∀ᶠ m in atTop, Protected (H.mesh m) ∧
        ∃ L : Layer D Y.D (H.mesh m) m,
          L.r = depth X ∧ L.chart = J.prismMap (actual X) ∧
          ∃ (A : Batch D L.G) (S : L.Start A) (r : Finish.Ready A.fixed q)
            (b : BoundaryTraceRefinement (Z.presentation R₁ T) A.fixed),
            S.Insertions ∧ Foot.Projected S ∧ Foot.AllNodes S ∧
            (∀ {K : ℝ≥0} (U : Height X K), Lifted S U (move J.T U) (J.prismMap U)) ∧
            ∀ ell : ℝ, 0 < ell → PrismDirect B₀ (by omega) W ell (kit S b r) S.roots := by
  intro D B₀ I
  have h := Shell.neither_extreme hd hq I
  exact ⟨holder q,rfl,h.1,h.2,boundary (by omega) hq B₀ (holder q) I⟩

end Route
end RitzPk.FitV9.Tube.Fold
end
