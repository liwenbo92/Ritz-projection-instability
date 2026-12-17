import RitzPk.ProductV9Core
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
namespace RitzPk.FitV9.Tube.Fold
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry Set Metric Filter MeasureTheory
open RitzMain.Geometry.AffineInterpolation
open Completion Completion.Geometry Completion.Public Completion.Geometry.Prism
open QualitativeFlow PersistentReference PersistentFixed
open RitzMain.Geometry.OrderedRefinement RitzMain.Geometry.Collar
open scoped Classical Topology NNReal ContDiff
variable {n m : ℕ} {D O : TopologicalSpace.Opens (E (n+1))}
  {M : BoundaryFittedMesh O} {L : Layer D O M m} {A : Batch D L.G}
attribute [local instance] ord
namespace ProductError
open Fiber
open Foot Inter FullMappedNodal PolynomialNodal

open P18 GaugeLevel Presentation Steps
open PolynomialHistory PolynomialHistory.NodalImage PolynomialHistory.V09
variable {q : ℕ} {X : Base D} {R : FixedRealization (innerDomain X.B)} {V : Stage R 1}
  (J : Join X V) {M₀ : BoundaryFittedMesh V.domain} {W : Layer D V.domain M₀ m}
  {B : Batch D W.G}

variable {K : ℝ≥0} {Z : Height X K} (S : W.Start B) {j : ℕ}

def Local (S : W.Start B) (Z : Height X K) (q j : ℕ) (b : ℝ) :=
  let T := stage S.order j
  ∀ i : Fin T.mesh.n,
    (∀ x ∈ (T.mesh.T i).cell, NodalImage.nodal T.mesh q x - move J.T Z x = 0) ∨
    let c := (B.chart (T.parent i)).A
    let H := b * dyadic j
    let F := J.prismMap Z
    ∃ U : Steps.Tile M₀ m, B.nodes (T.parent i) = U.nodes W.r ∧
    ∀ v ∈ c '' (T.mesh.T i).refCell,
      (∃ p : E (n+1) → E (n+1), VectorPolynomial q p ∧
        ∀ x ∈ (T.mesh.T i).refCell, model V Z v (c x) =
          frozen (V:=V) (scalar V Z v) (c x) + p x) ∧
      (∀ w ∈ c '' (T.mesh.T i).refCell,
        ‖F w - model V Z v w‖ ≤ (8*(K:ℝ)*Bnd X)*H^2) ∧
      ∀ w ∈ c '' (T.mesh.T i).refCell, ∀ z ∈ c '' (T.mesh.T i).refCell,
        dist (F w - model V Z v w) (F z - model V Z v z) ≤ (8*(K:ℝ)*Bnd X)*H*dist w z

theorem local_model (hq : 0 < q) (hr : W.r = depth X) :
    ∃ b : ℝ, 0 < b ∧ ∀ (K : ℝ≥0) (Z : Height X K) (j : ℕ) (g : E (n+1) → ℝ),
      (∀ w ∈ W.band, approx S.order q j g (W.chart w) = Z.z (Join.base V w.1)) →
        Local J S Z q j b := by
  obtain ⟨C,hC,hl⟩ := W.metric
  obtain ⟨_,b,_,_,hb,_,hd⟩ := (history (by omega) S.order).bounds
  refine ⟨C*b,mul_pos hC hb,?_⟩
  intro K Z j g hg
  let T := stage S.order j
  intro i
  rcases S.built.tags (T.parent i) with ⟨s,he⟩|⟨U,he⟩
  · exact Or.inl (core_error J Z hq T i he)
  let c := (B.chart (T.parent i)).A
  let P := c '' (T.mesh.T i).refCell
  have hw (w) (h : w ∈ P) : w ∈ W.band ∧ W.chart w ∈ (T.mesh.T i).cell := by
    obtain ⟨x,hx,rfl⟩ := h
    obtain ⟨h₁,h₂⟩ := tag (Y:=S) (j:=j) (t:=i) he.symm rfl hx
    exact ⟨h₁,h₂ ▸ (T.mesh.T i).mapsForward hx⟩
  refine Or.inr ⟨U,he.symm,?_⟩
  intro v hv
  have hv' := hw v hv
  have sz (w) (h : w ∈ P) : dist w v ≤ C*b*dyadic j := by
    rw [mul_assoc]
    exact (hl w (hw w h).1 v hv'.1).2.trans (mul_le_mul_of_nonneg_left
      ((dist_le_diam_of_mem (T.mesh.T i).compactCell.isBounded (hw w h).2 hv'.2).trans
        (hd j i).2.1) hC.le)
  exact ⟨polynomial S hq hg i he.symm v,
    fun w h => at_center J Z hr hv'.1 (hw w h).1 (sz w h),
    fun w h z h' => scale J Z hr w z (hw w h).1 (hw z h').1 hv'.1 (sz w h) (sz z h')⟩

end ProductError
end RitzPk.FitV9.Tube.Fold
end
