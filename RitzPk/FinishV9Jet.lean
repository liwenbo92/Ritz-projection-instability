import RitzPk.FinishV9Chart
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
namespace Finish

theorem smooth {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (a : E d →ᵃ[ℝ] W) {k : WithTop ℕ∞} : ContDiff ℝ k (a : E d → W) := by
  have e : (a : E d → W) = fun x => a.linear.toContinuousLinearMap x + a 0 := by
    funext x
    simpa using a.map_vadd (0 : E d) x
  rw [e]
  exact a.linear.toContinuousLinearMap.contDiff.add contDiff_const

theorem restrictJet {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {S V : Set X} {g : X → Y} {α : ℝ}
    (h : Jet q α g S) (hv : V ⊆ S) : Jet q α g V := by
  obtain ⟨hc,C,hC,hf⟩ := h
  exact ⟨fun x hx => hc x (hv hx),C,hC,fun x hx y hy => hf x (hv hx) y (hv hy)⟩

variable [NeZero d] {B : Data Ω q N} {X : Base Ω} {Y : (projected X B).Flattening}
  {R₀ : ResolvedDomain Y.D Y.tests} {H : AffineHierarchy Y.D R₀.mesh}
  {J : Weld X B Y} {V : Layer Ω Y.D (H.mesh m) m} {A₁ : Batch Ω V.G}

theorem cell (ha : Assembly J R₀ H) (hr : V.r = depth X)
    (hc : V.chart = J.prismMap (actual X)) (hA : V.Built A₁) (i : Fin A₁.n) :
    ∃ f : E d → E d, EqOn f (A₁.chart i).T.T.forward (A₁.chart i).T.T.refCell ∧
    ∀ α : ℝ, 0 < α → α < 1 → Jet q α f (A₁.chart i).T.T.refCell := by
  let C := A₁.chart i
  have hk := Host.chart_ref_compact C.T.T
  have ht : MapsTo C.A C.T.T.refCell (convexHull ℝ (A₁.nodes i)) := by
    rw [← C.full]
    exact mapsTo_image _ _
  rcases hA.tags i with ⟨s,hs⟩|⟨U,hu⟩
  · let f := (LinearMap.fst ℝ (E d) ℝ).toAffineMap.comp C.A
    refine ⟨f,?_,fun α hα hα' => extra hα hα'.le hk (fun _ _ => (smooth f).contDiffAt)⟩
    intro x hx
    have h := (congrArg (convexHull ℝ) hs).symm.subset (ht hx)
    rw [Layer.bed,← AffineMap.image_convexHull] at h
    obtain ⟨y,_,hy⟩ := h
    refine Eq.trans ?_ (C.agrees hx).symm
    change (C.A x).1 = V.G (C.A x)
    rw [← hy,V.bottom]
    rfl
  obtain ⟨g,hg,hj,_⟩ := ha.closed_pieces m U.face U.mem U.bd
  have hsub : C.A '' C.T.T.refCell ⊆
      convexHull ℝ (U.face : Set (E d)) ×ˢ Icc (-X.B.T) X.B.T := by
    rw [C.full,← hu,V.stair]
    rintro ⟨x,t⟩ hx
    have hy := (V.sub U hx).2
    change t ∈ Icc (-V.r) 0 at hy
    rw [hr,depth] at hy
    refine ⟨?_,by change -X.B.T ≤ t; linarith [hy.1,X.B.time_pos],
      by change t ≤ X.B.T; linarith [hy.2,X.B.time_pos]⟩
    rw [← U.projection V.r]
    exact ⟨(x,t),hx,rfl⟩
  refine ⟨g ∘ C.A,?_,fun α hα hα' =>
    (restrictJet (hj α hα hα') hsub).pre (fun _ _ => (smooth C.A).contDiffAt) hα hα'.le hk⟩
  intro x hx
  have h := (congrArg (convexHull ℝ) hu).symm.subset (ht hx)
  rw [V.stair] at h
  refine (hg (hsub (mem_image_of_mem _ hx))).trans ?_
  rw [← hc,← V.eq (V.sub U h)]
  exact (C.agrees hx).symm

end Finish
end RitzPk.FitV9.Tube.Fold
end
