import RitzPk.FiberV9Line
import RitzPk.FiberV9Data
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
namespace Fiber
open Foot Inter FullMappedNodal PolynomialNodal

open P18 GaugeLevel Presentation Steps
open PolynomialHistory PolynomialHistory.NodalImage PolynomialHistory.V09
variable {q : ℕ} {X : Base D} {R : FixedRealization (innerDomain X.B)} {V : Stage R 1}
  (J : Join X V) {M₀ : BoundaryFittedMesh V.domain} {W : Layer D V.domain M₀ m}
  {B : Batch D W.G}

theorem on_band (hd : 2 ≤ n+1) (hq : 0 < q)
    (hl : HasOneSidedLipschitzBoundary (D : Set (E (n+1)))) (hX : Margin X)
    (hc : W.chart = J.prismMap (actual X)) (S : W.Start B) :
    ∃ (C : ℝ) (U : ℝ≥0), 0 < C ∧ ∀ᶠ j in atTop, ∃ Z : Height X U,
      Sampled S.order q j Z ∧ (∀ p ∈ Inter.edge X, |Z.z p - X.b p| ≤ C * dyadic j) ∧
      ∃ g : E (n+1) → ℝ, ∀ w ∈ W.band, g (W.chart w) = X.b (Join.base V w.1) ∧
        approx S.order q j g (W.chart w) = Z.z (Join.base V w.1) := by
  obtain ⟨g,K,hg,he,hw⟩ := field J hc
  have hv : Vertical W g := by
    intro w h z h' heq
    rw [hw _ h,hw _ h',heq]
  have hf : LipschitzWith (Height.bound X X.K) (Inter.chart X) :=
    LipschitzWith.of_dist_le_mul (fun x y => ((actual X).both x y).1)
  have hp : MapsTo (Inter.chart X) (Inter.edge X) (frontier (D : Set (E (n+1)))) :=
    mapsTo_iff_image_subset.mpr (Inter.image X).subset
  have hr : (innerDomain X.B : Set (E (n+1))) =
      interior (closure (innerDomain X.B : Set (E (n+1)))) := by
    symm
    apply regular_open_of_boundaryGraphs (innerDomain X.B).isOpen
    intro z hz
    exact ⟨(inner_regular X.B _ _ 2 z hz).choose⟩
  have hy : (V.domain : Set (E (n+1))) = interior (closure (V.domain : Set (E (n+1)))) :=
    CellwiseLift.regular_image V.home rfl hr
  obtain ⟨C,U,hC,h⟩ := surface S.order hd hq hl hg
  obtain ⟨δ,hδ,hd'⟩ := hX
  refine ⟨C,U*Height.bound X X.K,hC,?_⟩
  have ht : Tendsto (fun j => C * dyadic j) atTop (𝓝 0) := by
    simpa using dyadic_tendsto_zero.const_mul C
  filter_upwards [ht.eventually (gt_mem_nhds hδ)] with j hj
  let z := approx S.order q j g ∘ Inter.chart X
  have err (p) (h₀ : p ∈ Inter.edge X) : |z p - X.b p| ≤ C * dyadic j := by
    rw [← he h₀,← Real.norm_eq_abs]
    exact (h j).2 _ (hp h₀)
  have sm (p) (h₀ : p ∈ Inter.edge X) :
      |z p| ≤ X.B.T/2 ∧ (X.W.L : ℝ)*|z p| ≤ 1/2 := by
    have hv : |z p| ≤ |X.b p|+δ := by
      have hdj : C * dyadic j < δ := hj
      linarith only [hdj,abs_sub_abs_le_abs_sub (z p) (X.b p),err p h₀]
    exact ⟨hv.trans (hd' p h₀).1,(mul_le_mul_of_nonneg_left hv X.W.L.coe_nonneg).trans (hd' p h₀).2⟩
  refine ⟨⟨z,(h j).1.comp hf.lipschitzOnWith hp,sm⟩,⟨g,he,rfl,?_⟩,err,g,?_⟩
  · intro i a p h₀ ha
    change approx S.order q j g (Inter.chart X p) = X.b p
    rw [← he h₀,Function.comp_apply,ha]
    exact interpolant_node (stage S.order j).realization q hq g i a
  intro w hw'
  refine ⟨hw w hw',?_⟩
  change approx S.order q j g (W.chart w) = approx S.order q j g (Inter.chart X (Join.base V w.1))
  rw [← tip J hc hw'.1]
  exact vertical S hq hv hy j w hw' _ ⟨hw'.1,neg_nonpos.mpr W.pos.le,le_rfl⟩ rfl

end Fiber
end RitzPk.FitV9.Tube.Fold
end
