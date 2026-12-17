import RitzPk.MildV9Rows
import RitzPk.MildV9Change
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

def reference {P : BoundaryPresentation D 1} (S : L.Start A)
    (b : BoundaryTraceRefinement P A.fixed) : ReconstructedBoundaryReference P :=
  let h := (core S).choose_spec
  ⟨A.fixed,b,(core S).choose,h.1,h.2.1,h.2.2.1,fun i hi =>
      flat S i hi.choose_spec.1 (h.2.2.2.1 hi.choose_spec.2)⟩

set_option maxHeartbeats 4000000 in
theorem c1 (hd : 2 ≤ n+1) (hb : Bornology.IsBounded (D : Set (E (n+1))))
    (hn : (D : Set (E (n+1))).Nonempty)
    (h : HasOneSidedRegularBoundary (D : Set (E (n+1))) 1) :
    ∃ (N : ℕ) (B₀ : Data D 1 N) (I : B₀.Joins 1)
      (Z : B₀.Flattening) (R₁ : ResolvedDomain Z.D Z.tests) (T : ResolvedDomain.FacetTable R₁.mesh)
      (W : (Z.presentation R₁ T).MixedJoins 1),
      W.selected = B₀.β '' carrier I.pieces ∧ W.selected = ∅ ∧
    ∃ X : Base D, ∀ ε : ℝ, 0 < ε →
      ∃ (Y : (projected X B₀).Flattening) (R : ResolvedDomain Y.D Y.tests)
        (J : Weld X B₀ Y) (H : AffineHierarchy Y.D R.mesh),
        (∀ x, ‖Y.F.symm x - x‖ ≤ ε) ∧
        (∀ x y, dist (Y.F.symm x-x) (Y.F.symm y-y) ≤ ε * dist x y) ∧
        ∀ᶠ m in atTop, Protected (H.mesh m) ∧
        ∃ L : Layer D Y.D (H.mesh m) m,
          L.r = depth X ∧ L.chart = J.prismMap (actual X) ∧
          ∃ (A : Batch D L.G) (S : L.Start A)
            (_b : BoundaryTraceRefinement (Z.presentation R₁ T) A.fixed),
            (∀ i, ∀ x ∈ (A.fixed.mesh.T i).refCell, ContDiffAt ℝ 1 (A.fixed.mesh.T i).forward x) ∧
            S.Insertions ∧ Foot.Projected S ∧ Foot.AllNodes S ∧
            (∀ {K : ℝ≥0} (U : Height X K), Lifted S U (move J.T U) (J.prismMap U)) ∧
            FitV9.Tangent.Complete hd S.I S.roots := by

  obtain ⟨N,B₀,I,hi⟩ := FitV9.Orders.mild hd hb hn h
  have hq := le_refl (1:ℕ)
  obtain ⟨Z⟩ := B₀.flatten (by omega) hq
  obtain ⟨R₁⟩ := Z.resolve hd
  obtain ⟨T⟩ := ResolvedDomain.nonempty_facetTable R₁.mesh hd Z.nonempty Z.regular
  obtain ⟨W,hW⟩ := (Z.refinement R₁ T).joins 1 I
  obtain ⟨X,hX⟩ := mixed_prisms hd hq B₀
  refine ⟨N,B₀,I,Z,R₁,T,W,hW,hW.trans hi,X,?_⟩
  intro ε hε
  obtain ⟨Y,_,J,h₁,h₂,_⟩ := hX ε hε
  obtain ⟨R,hm⟩ := matching Y Z R₁ T hd
  obtain ⟨H⟩ := exists_affineHierarchy hd Y.D Y.bounded Y.nonempty R.mesh
  refine ⟨Y,R,J,H,h₁,h₂,?_⟩
  filter_upwards [protect H Y.nonempty] with m hp
  obtain ⟨C,hC,hb'⟩ := Steps.uniform J X.K
  have he := Steps.ends J (actual X)
  have h : closure ((actual X).home '' (X.B.proxy : Set (E (n+1)))) =
      (H.mesh m).complex.space ∪ ⋃ U : Tile (H.mesh m) m, J.prismMap (actual X) '' U.cell (depth X) := by
    rw [(H.mesh m).carrier_eq,← image_iUnion,tiles (H.mesh m) m Y.regular (positive X)]
    exact (Steps.separation J (actual X)).1
  rw [actual_image] at he h
  let L : Layer D Y.D (H.mesh m) m :=
    ⟨depth X,positive X,J.prismMap (actual X),regular B₀.oneSided,h,fun _ => J.inner (actual X),
      he,⟨C,hC,hb' (actual X)⟩,fun ⟨_,_⟩ hx hy => (Steps.interface J (actual X) hx hy).1,
      Steps.core_meet J (actual X),Y.nonempty⟩
  obtain ⟨A,⟨S⟩,r⟩ := Finish.mild_init (V:=L) (J := J) (by omega) rfl rfl hp
  obtain ⟨b⟩ := trace hd S (hm H m) (glue Z R₁ T J rfl)
  refine ⟨hp,L,rfl,rfl,A,S,b,r,S.insertions hd,Foot.projected_grid S,Foot.all_nodes S,
    fun U => lifted (weld_motion J S rfl U),?_⟩

  have ha' : A.fixed.mesh.WholeMapAffine (S.I.subdivision.parent S.I.cell) := by
    rw [S.parent]
    exact S.affine
  exact FitV9.Tangent.mild_direct hd hb W (hW.trans hi) (reference S b) S.I S.roots
    (core S).choose_spec.2.2.2.2 ha' r

end Route
end RitzPk.FitV9.Tube.Fold
end
