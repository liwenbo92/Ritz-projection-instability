import RitzPk.InnerV9Stage
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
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
namespace Inner
open Foot Inter FullMappedNodal PolynomialNodal

open P18 GaugeLevel Presentation Steps
open PolynomialHistory PolynomialHistory.NodalImage PolynomialHistory.V09
variable {q : ℕ} {X : Base D} {R : FixedRealization (innerDomain X.B)} {V : Stage R 1}
  (J : Join X V) {M₀ : BoundaryFittedMesh V.domain} {W : Layer D V.domain M₀ m}
  {B : Batch D W.G}

open ProductError

variable {K : ℝ≥0} {Z : Height X K} {j : ℕ}

open FixedChart
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

open Fiber
variable (S : W.Start B)

def Outcome (q : ℕ) : Prop :=
  ∀ L : ℝ≥0, ∃ (K : ℝ≥0) (C b A F κ R : ℝ) (G I : ℕ → ℝ),
    0 < C ∧ 0 < b ∧ 0 < A ∧ 0 < F ∧ 0 < κ ∧ 0 < R ∧ (∀ i, 0 < G i) ∧ (∀ i, 0 < I i) ∧
    ∀ᶠ j in atTop, ∃ Z : Height X K,
      Sampled S.order q j Z ∧ (∀ p ∈ Inter.edge X, |Z.z p-X.b p| ≤ F * dyadic j) ∧
      Exact J S Z q j ∧
      (∃ g : E (n+1) → ℝ, ∀ w ∈ W.band, approx S.order q j g (W.chart w) = Z.z (Join.base V w.1)) ∧
      Lifted S Z (move J.T Z) (J.prismMap Z) ∧
      (mesh S j).maxDiameter ≤ b * dyadic j ∧
      CellComparison (stage S.order j).realization q (move J.T Z) C (dyadic j) ∧
      ∃ (e : Repair (stage S.order j).realization q (move J.T Z) A j L)
        (Y : Stage (stage S.order j).realization q (2*cost X K)),
        Y.home = (move J.T Z).trans e.map ∧ Y.mesh.MetricBounds R ∧ Y.mesh.ShapeBound κ ∧
        (∀ x, dist (Y.home x) x ≤ A * dyadic j ^ 2 + F * dyadic j * X.A.L) ∧
        (∀ t : ℕ, 1 ≤ t → ∀ i x, x ∈ (Y.mesh.T i).refCell →
          ‖iteratedFDeriv ℝ t (Y.mesh.T i).forward x‖ ≤ G t * diam (Y.mesh.T i).cell) ∧
        (∀ t : ℕ, 1 ≤ t → t ≤ q+1 → ∀ i x, x ∈ (Y.mesh.T i).cell →
          ‖iteratedFDeriv ℝ t (Y.mesh.T i).inverse x‖ ≤
            I t * diam (Y.mesh.T i).cell ^ (-(t : ℝ)))

theorem produce (hd : 2 ≤ n+1) (hq : 0 < q)
    (hb : Bornology.IsBounded (D : Set (E (n+1))))
    (hl : HasOneSidedLipschitzBoundary (D : Set (E (n+1)))) (hX : Margin X)
    (hr : W.r = depth X) (hc : W.chart = J.prismMap (actual X))
    (hp : Pieces V M₀ m) : Outcome J S q := by
  intro L
  obtain ⟨F,K,hF,he⟩ := on_band J hd hq hl hX hc S
  obtain ⟨C,b,hC,hb',h⟩ := comparison J S hq hr hc hp K
  obtain ⟨A,hA,ha⟩ := repair hq hl hb hC hb' (cost X K) L
  haveI : NeZero (2*cost X K) := ⟨ne_of_gt (by unfold cost; positivity)⟩
  obtain ⟨κ,R,hκ,hR,hs⟩ := stage_exists (q:=q) S (2*cost X K)
  obtain ⟨G,hG,hg⟩ := stage_forward_linear_with (2*cost X K) (by omega : 0 < n+1) hq
  obtain ⟨I,hI,hi⟩ := stage_inverse_rates_with (2*cost X K) (by omega : 0 < n+1) hq hR
  refine ⟨K,C,b,A,F,κ,R,G,I,hC,hb',hA,hF,hκ,hR,hG,hI,?_⟩
  filter_upwards [he,ha] with j hj ha'
  obtain ⟨Z,hz,hf,g,hw⟩ := hj
  have hx := exact_nodes J S hq hr hc hw
  obtain ⟨hm,hc'⟩ := h j Z hx ⟨g,fun w h => (hw w h).2⟩
  have hu := join_motion J S hc Z
  obtain ⟨e⟩ := ha' _ _ hm hc' (hu.1.lower.weaken ((le_max_right _ _).trans le_add_self))
  obtain ⟨P,hP⟩ := motion J S hq hc e
  obtain ⟨Y,hY,hM,hS⟩ := hs j P
  refine ⟨Z,hz,hf,hx,⟨g,fun w h => (hw w h).2⟩,lifted hu,hm,hc',e,Y,hY.trans hP,hM,hS,?_,hg Y,hi Y hM⟩
  intro x
  rw [hY,hP]
  exact (dist_triangle _ (move J.T Z x) _).trans (add_le_add (e.displacement _)
    (moved J Z (mul_pos hF (dyadic_pos j)) hf x))

end Inner
end RitzPk.FitV9.Tube.Fold
end
