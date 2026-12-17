import RitzPk.RouteV9Direct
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

variable {B₀ : Data D q N} {X : Base D} {Y : (projected X B₀).Flattening}
    (Z : B₀.Flattening) (R₁ : ResolvedDomain Z.D Z.tests) (T : ResolvedDomain.FacetTable R₁.mesh)

theorem glue (J : Weld X B₀ Y) {M₀ : BoundaryFittedMesh Y.D} {V : Layer D Y.D M₀ m}
    (h : V.chart = J.prismMap (actual X)) :
    Glue (Z.presentation R₁ T) V (labels Y Z) := by
  intro i x hx hy
  rw [h,J.outer hx,((Z.presentation R₁ T).extension i).agrees hy]
  exact (Z.restores ((Y.frontier_criterion x).mp hx).1).symm.trans
    (Z.agrees R₁ (T.cell i) (T.face i) hy).symm

open RitzPk.FitV9.Linked
theorem matched (hd : 2 ≤ n+1) (hq : 1 ≤ q) (hh : B₀.HolderBelowOne)
    (W : (Z.presentation R₁ T).MixedJoins q) :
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
            ∀ ell : ℝ, 0 < ell → PrismDirect B₀ hd W ell (kit S b r) S.roots := by
  obtain ⟨X,hX⟩ := fitted_prisms hd hq B₀ hh
  refine ⟨X,?_⟩
  intro ε hε
  obtain ⟨Y,_,J,h₁,h₂,_⟩ := hX ε hε
  obtain ⟨R,hm⟩ := matching Y Z R₁ T hd
  obtain ⟨H⟩ := exists_affineHierarchy hd Y.D Y.bounded Y.nonempty R.mesh
  have ha := assemble J R H hq hh
  refine ⟨Y,R,J,H,h₁,h₂,ha,?_⟩
  filter_upwards [ha.protected_cells] with m hp
  obtain ⟨C,hC,hb'⟩ := Steps.uniform J X.K
  have he := Steps.ends J (actual X)
  have h := (ha.physical _ (actual X) m).2.1
  rw [actual_image] at he h
  let L : Layer D Y.D (H.mesh m) m :=
    ⟨depth X,positive X,J.prismMap (actual X),regular B₀.oneSided,h,fun _ => J.inner (actual X),
      he,⟨C,hC,hb' (actual X)⟩,fun ⟨_,_⟩ hx hy => (Steps.interface J (actual X) hx hy).1,
      Steps.core_meet J (actual X),Y.nonempty⟩
  obtain ⟨A,⟨S⟩,r⟩ := Finish.initial (V:=L) (by omega) hq ha rfl rfl hp
  obtain ⟨b⟩ := trace hd S (hm H m) (glue Z R₁ T J rfl)
  refine ⟨hp,L,rfl,rfl,A,S,r,b,S.insertions hd,Foot.projected_grid S,Foot.all_nodes S,
    fun U => lifted (weld_motion J S rfl U),?_⟩
  exact fun _ hpos => prism_direct hd hq B₀ (Z.refinement R₁ T) W (kit S b r) S.roots hpos

end Route
end RitzPk.FitV9.Tube.Fold
end
