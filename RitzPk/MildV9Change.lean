import RitzPk.MildV9Data
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace RitzPk.FitV9.Tube
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Filter
open Completion.Geometry.P18 Completion.Public
open scoped Classical Topology NNReal ContDiff
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} {A : RoughGauge Ω}

open GaugeLevel
variable {X : Base Ω} {K : ℝ≥0} (Z : Height X K)

open Completion Completion.Geometry
variable (B : GaugeLevel A)

open Presentation Completion.HighDim.SourceRelative
variable [NeZero d] {N : ℕ} {D : Data Ω 1 N}

variable {Y : (projected X D).Flattening}
namespace Weld
variable (J : Weld X D Y)

open RitzPk.FitV9.Closed

theorem one_order (R : ResolvedDomain Y.D Y.tests) :
  ∀ s ∈ R.mesh.complex.faces, convexHull ℝ (s : Set (E d)) ⊆ frontier (Y.D : Set (E d)) →
    let S := convexHull ℝ (s : Set (E d)) ×ˢ Icc (-X.B.T) X.B.T
    ∃ g : E d × ℝ → E d, EqOn g (J.prismMap (actual X)) S ∧

      ∀ x ∈ S, ContDiffAt ℝ 1 g x := by
  intro s hs h
  obtain ⟨σ,hσ,a,ha,hm⟩ := Y.facet_label R s hs h
  let P := D.patch σ hσ
  let S := convexHull ℝ (s : Set (E d))
  let U := S ×ˢ Icc (-X.B.T) X.B.T
  let f := P.map ∘ a
  let g := prismExtension X f
  have hf (x) (hx : x ∈ S) : ContDiffAt ℝ 1 f x :=
    (P.regular.contDiffAt (P.isOpen.mem_nhds (P.contains (hm hx)))).comp x (aff_smooth a).contDiffAt
  have he (x) (hx : x ∈ S) : f x ∈ frontier (Ω : Set (E d)) := by
    rw [show f x = D.β (a x) from P.agrees (hm hx)]
    exact edge D (face_subset hσ (hm hx))
  have eq : EqOn g (J.prismMap (actual X)) U := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    exact (J.extension_eq (h hx) (f := f)
      (by rw [ha hx]; exact P.agrees (hm hx)) (abs_le.mpr ht)).symm
  refine ⟨g,eq,fun w hw => ?_⟩
  simpa only [Nat.cast_one] using extension_regular (q := 1) X (hf _ hw.1) (he _ hw.1) w.2

end Weld
end RitzPk.FitV9.Tube
end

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

theorem mild_cell (hr : V.r = depth X)
    (hc : V.chart = J.prismMap (actual X)) (hA : V.Built A₁) (i : Fin A₁.n) :
    ∃ f : E d → E d, EqOn f (A₁.chart i).T.T.forward (A₁.chart i).T.T.refCell ∧
    ∀ x ∈ (A₁.chart i).T.T.refCell, ContDiffAt ℝ 1 f x := by
  let C := A₁.chart i
  have ht : MapsTo C.A C.T.T.refCell (convexHull ℝ (A₁.nodes i)) := by
    rw [← C.full]
    exact mapsTo_image _ _
  rcases hA.tags i with ⟨s,hs⟩|⟨U,hu⟩
  · let f := (LinearMap.fst ℝ (E d) ℝ).toAffineMap.comp C.A
    refine ⟨f,?_,fun _ _ => (smooth f).contDiffAt⟩
    intro x hx
    have h := (congrArg (convexHull ℝ) hs).symm.subset (ht hx)
    rw [Layer.bed,← AffineMap.image_convexHull] at h
    obtain ⟨y,_,hy⟩ := h
    refine Eq.trans ?_ (C.agrees hx).symm
    change (C.A x).1 = V.G (C.A x)
    rw [← hy,V.bottom]
    rfl
  obtain ⟨g,hg,hj⟩ := J.one_order (refineCore R₀ H m) U.face U.mem U.bd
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
  refine ⟨g ∘ C.A,?_,fun x hx =>
    (hj _ (hsub (mem_image_of_mem _ hx))).comp x (smooth C.A).contDiffAt⟩
  intro x hx
  have h := (congrArg (convexHull ℝ) hu).symm.subset (ht hx)
  rw [V.stair] at h
  refine (hg (hsub (mem_image_of_mem _ hx))).trans ?_
  rw [← hc,← V.eq (V.sub U h)]
  exact (C.agrees hx).symm

theorem mild_init (hd : 0 < d) (hr : V.r = depth X)
    (hc : V.chart = J.prismMap (actual X)) (hp : Protected (H.mesh m)) :
    ∃ A, Nonempty (V.Start A) ∧
      ∀ i, ∀ x ∈ (A.fixed.mesh.T i).refCell, ContDiffAt ℝ 1 (A.fixed.mesh.T i).forward x := by
  obtain ⟨A,hA⟩ := V.build
  choose f he hj using mild_cell (J := J) hr hc hA
  exact ⟨replace A f he,start hd (built hA f he) hp,hj⟩

end Finish
end RitzPk.FitV9.Tube.Fold
end
