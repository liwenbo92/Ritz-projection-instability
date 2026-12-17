import RitzPk.RouteV9Roots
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
def PrismDirect (A : Data Ω q N) (hd : 2 ≤ n+1) {P : BoundaryPresentation Ω q} (J : P.MixedJoins q) (ell : ℝ)
    (Y : Tube.Fold.Route.Kit P) (Z : Centered.Roots Y.I) : Prop :=
    ∃ (B : TopologicalSpace.Opens (E (n+1))) (hB : Ω ≤ B),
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

theorem prism_direct (hd : 2 ≤ n+1) (hq : 1 ≤ q) {P : BoundaryPresentation Ω q}
    (A : Data Ω q N) (W : Refinement A P) (J : P.MixedJoins q)
    (Y : Tube.Fold.Route.Kit P) (Z : Centered.Roots Y.I) (hell : 0 < ell) :
    PrismDirect A hd J ell Y Z := by
  obtain ⟨B,hB,hz,hb,L,T,b,M,hM,h⟩ := prism_roots hd hq J Y Z hell
  obtain ⟨u,_,win⟩ := h 1 zero_lt_one
  obtain ⟨_,_,D,_,_,hf,_⟩ := win 0 1 2 zero_lt_one one_lt_two
  obtain ⟨U,hU,hp,_⟩ := totalize D.address_eq hf
  refine ⟨B,hB,hz,hb,L,U,b,M,hU,hM,?_⟩
  intro ε he
  obtain ⟨v,hv,hv'⟩ := h ε he
  refine ⟨v,hv,?_⟩
  intro s Λ ν hΛ hν
  obtain ⟨r,t,D,m,hg,ht,rest⟩ := hv' s Λ ν hΛ hν
  exact ⟨r,t,D,m,hg,ht.transfer hp,fun j =>
    prism_tiled_row A W (W.cover_physical (by omega)) Y D (2*j+m),rest⟩
end RitzPk.FitV9.Linked
end
