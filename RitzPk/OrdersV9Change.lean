import RitzPk.OrdersV9Prisms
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

variable [NeZero d] {B : Data Ω 1 N} {X : Base Ω} {Y : (projected X B).Flattening}
  {R₀ : ResolvedDomain Y.D Y.tests} {H : AffineHierarchy Y.D R₀.mesh}
  {J : Weld X B Y} {V : Layer Ω Y.D (H.mesh m) m} {A₁ : Batch Ω V.G}

theorem all_cell (hh : FitV9.Orders.Smooth B) (hr : V.r = depth X)
    (hc : V.chart = J.prismMap (actual X)) (hA : V.Built A₁) (i : Fin A₁.n) :
    ∃ f : E d → E d, EqOn f (A₁.chart i).T.T.forward (A₁.chart i).T.T.refCell ∧
    ∀ (p : ℕ) x, x ∈ (A₁.chart i).T.T.refCell → ContDiffAt ℝ p f x := by
  let C := A₁.chart i
  have ht : MapsTo C.A C.T.T.refCell (convexHull ℝ (A₁.nodes i)) := by
    rw [← C.full]
    exact mapsTo_image _ _
  rcases hA.tags i with ⟨s,hs⟩|⟨U,hu⟩
  · let f := (LinearMap.fst ℝ (E d) ℝ).toAffineMap.comp C.A
    refine ⟨f,?_,fun _ _ _ => (smooth f).contDiffAt⟩
    intro x hx
    have h := (congrArg (convexHull ℝ) hs).symm.subset (ht hx)
    rw [Layer.bed,← AffineMap.image_convexHull] at h
    obtain ⟨y,_,hy⟩ := h
    refine Eq.trans ?_ (C.agrees hx).symm
    change (C.A x).1 = V.G (C.A x)
    rw [← hy,V.bottom]
    rfl
  obtain ⟨g,hg,hj⟩ := J.all_orders (refineCore R₀ H m) hh U.face U.mem U.bd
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
  refine ⟨g ∘ C.A,?_,fun p x hx =>
    (hj p _ (hsub (mem_image_of_mem _ hx))).comp x (smooth C.A).contDiffAt⟩
  intro x hx
  have h := (congrArg (convexHull ℝ) hu).symm.subset (ht hx)
  rw [V.stair] at h
  refine (hg (hsub (mem_image_of_mem _ hx))).trans ?_
  rw [← hc,← V.eq (V.sub U h)]
  exact (C.agrees hx).symm

def All (R : FixedRealization Ω) :=
  ∀ (p : ℕ) i, Nonempty (RegularCellExtension (R.mesh.T i) p)

theorem every (hd : 0 < d) (hh : FitV9.Orders.Smooth B) (hr : V.r = depth X)
    (hc : V.chart = J.prismMap (actual X)) (hp : Protected (H.mesh m)) :
    ∃ A, Nonempty (V.Start A) ∧ All A.fixed := by
  obtain ⟨A,hA⟩ := V.build
  choose f he hj using all_cell (J := J) hh hr hc hA
  let W := replace A f he
  have h (i : Fin W.fixed.mesh.n) (p : ℕ) (x) (hx : x ∈ (W.fixed.mesh.T i).refCell) :
      ContDiffAt ℝ p (W.fixed.mesh.T i).forward x := hj i p x hx
  have reg (p : ℕ) (hp : 1 ≤ p) := ready hp W.fixed fun i α ha hb =>
    extra ha hb.le (Host.chart_ref_compact _) (h i (p+1))
  refine ⟨W,start hd (built hA f he) hp,fun p i => ?_⟩
  obtain ⟨D⟩ := (reg (p+1) (by omega)).1 i
  exact ⟨⟨_,D.neighborhood_open,D.contains,D.regular.of_le (by exact_mod_cast Nat.le_succ p),
    D.nonsingular⟩⟩

end Finish
end RitzPk.FitV9.Tube.Fold
end
