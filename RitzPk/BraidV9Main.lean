import RitzPk.BraidV9Joint
import RitzPk.BraidV9Lip
import RitzPk.BraidV9Tangent
import RitzPk.BraidV9Mixed
noncomputable section
set_option autoImplicit false
namespace RitzPk.FitV9.Linked
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open Completion Completion.Public Completion.Inputs Completion.Geometry.PersistentReference
open Completion.Public.PolynomialHistory Completion.Public.PolynomialHistory.Twin
open Set Filter MeasureTheory
open scoped Topology NNReal Distributions Classical
variable {n q k : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {R : FixedRealization Ω} {I : Grid.InitialReservoir R}
  {hd : 2 ≤ n+1} {C : StructuralConstants (n+1) B} {G : PolynomialGeometryConstants}
  {H : PersistentHistoryConstants (n+1) k} {ell ε Λ ν b : ℝ} {K : ℝ≥0}

open QualitativeFlow Presentation Presentation.Refinement
variable {N : ℕ}
open Completion.Geometry Completion.Public.PolynomialHistory.NodalImage
def TiledDirect (A : Data Ω q N) (hd : 2 ≤ n+1) {P : BoundaryPresentation Ω q} (J : P.MixedJoins q) (ell : ℝ) : Prop :=
    ∃ (Y : ProjectedCatalogue hd P) (Z : Centered.Roots Y.I) (B : TopologicalSpace.Opens (E (n+1))) (hB : Ω ≤ B),
    Tube.Fold.History Y.T.realization Z.order ∧ Bornology.IsBounded (B : Set (E (n+1))) ∧
    ∃ (L : Scheduled.Table Y.I J.selected q hd B ell) (T : Plan (n+1)) (b M : ℕ → ℝ),
    Full Ω q T ∧ (∀ s, 0 < M s) ∧
    ∀ ε : ℝ, 0 < ε → ∃ u : H01 Ω, Common Ω ε Y.I.support u ∧
    ∀ (s : ℕ) (Λ ν : ℝ), 0 < Λ → 1 < ν →
    ∃ (r t : ℕ) (D : Scheduled.Row Y.I J.selected q (s+1) hd (L.C s) (L.G s) (L.H s) ell
          (demand t) (slope t) r)
      (m : ℕ) (hg : ThinGrade D.family Λ ν m),
      let X := thinExtras D.motion hg
      let F := thinFamily D.family hg
      Follows T X (fun j => D.level (2*j+m)) (L.H s).coarseLower (L.H s).coarseUpper ∧
      (∀ j σ, σ ∈ A.facets → Tiled (X.mesh j) (X.globalHomeomorphism j '' (A.β '' face σ))) ∧
      HEq D (L.row r) ∧ (Centered.Physical Y.I (s+1) D.persistent.coarseLevel D.persistent.boundaryLevel D.raw ∧ Centered.Exterior Z D.persistent.boundaryLevel D.raw) ∧ Y.I.support ⊆ interior Y.T.core ∧ Scheduled.LocalRow D Y.T.core ∧ FitV8.FullLimits X (thinHistory D.history hg) ∧
      Nonempty (SharpPolynomialRates X (L.G s)) ∧
      (∀ j, FitV8.TargetNormals J X (L.G s) j ∧ FitV8.CompactStage X (b s) (M s) j) ∧
      (3 ≤ n+1 → FixedInputGrowth F (H01_inclusion hB u) ∧
        ∀ j, H01_inclusion (F.inner j) ((X.transport j).map u) = H01_inclusion hB u)

theorem boundary_history_direct (hd : 2 ≤ n+1) (hq : 1 ≤ q) (B : Data Ω q N)
    (h : B.HolderBelowOne) (J : Incident B) :
    ∃ (P : BoundaryPresentation Ω q) (R : Refinement B P),
      (∀ σ ∈ B.facets,
        (face σ = ⋃ i, ⋃ (_ : (R.part i).σ = σ), (R.part i).label '' refFace P i) ∧
        (B.β '' face σ = ⋃ i, ⋃ (_ : (R.part i).σ = σ), physFace P i)) ∧
      P.HolderBelowOne ∧ ∃ H : P.MixedJoins q, H.selected = B.β '' carrier J.pieces ∧
        ∀ ell : ℝ, 0 < ell → TiledDirect B hd H ell := by
  obtain ⟨P,R,cover,hP,H,he,all⟩ := boundary_direct hd hq B h J
  refine ⟨P,R,cover,hP,H,he,?_⟩
  intro ell hell
  obtain ⟨Y,Z,B',hB,hz,hb,L,T,b,M,hT,hM,h⟩ := all ell hell
  refine ⟨Y,Z,B',hB,hz,hb,L,T,b,M,hT,hM,?_⟩
  intro ε hε
  obtain ⟨u,hu,hv⟩ := h ε hε
  refine ⟨u,hu,?_⟩
  intro s Λ ν hΛ hν
  obtain ⟨r,t,D,m,hg,hf,rest⟩ := hv s Λ ν hΛ hν
  exact ⟨r,t,D,m,hg,hf,fun j => tiled_row B R (fun σ hs => (cover σ hs).2) Y D (2*j+m),rest⟩
end RitzPk.FitV9.Linked
end
