import RitzPk.InnerV9Select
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

open AffineExpressions
variable (V : Stage R 1) (H : AffineHierarchy V.domain (Plain.core V))

theorem facet (U : Steps.Tile (H.mesh m) m) :
    ∃ i, convexHull ℝ (U.face : Set (E (n+1))) ⊆ (V.mesh.T i).cell := by
  obtain ⟨t,ht⟩ := face_in_topCell (H.mesh m) U.mem
  let P := H.initialSubdivision m
  obtain ⟨i,hi⟩ := (Plain.same V).symm.subset
    (mem_range_self (f:=simplicialTopCellHull (Plain.core V).complex) (P.parent t))
  refine ⟨i,?_⟩
  change (V.mesh.T i).cell = _ at hi
  rw [hi]
  exact (convexHull_mono (show (U.face : Set (E (n+1))) ⊆ (t.val : Set (E (n+1))) from ht)).trans
    (P.subset t)

theorem closed (hr : Smooth (X:=X) R) (i : Fin V.mesh.n) :
    ∃ F : E (n+1) → E (n+1), EqOn F (Join.base V) (V.mesh.T i).cell ∧
      ∀ x ∈ (V.mesh.T i).cell, ContDiffAt ℝ 2 F x := by
  obtain ⟨e,he⟩ := Plain.is_affine V i
  let a := (V.lift.changeRef i).symm.toAffineMap.comp e.symm.toAffineMap
  have ha : ContDiff ℝ 2 (a : E (n+1) → E (n+1)) := by
    have h : (a : E (n+1) → E (n+1)) = fun x => a.linear.toContinuousLinearMap x + a 0 := by
      funext x
      simpa using a.map_vadd (0 : E (n+1)) x
    rw [h]
    exact a.linear.toContinuousLinearMap.contDiff.add contDiff_const
  have pull (x) (hx : x ∈ (V.mesh.T i).cell) :
      a x ∈ (R.mesh.T i).refCell ∧ (R.mesh.T i).forward (a x) = V.home.symm x := by
    have he' : e.symm x = (V.mesh.T i).inverse x := by
      apply e.injective
      rw [e.apply_symm_apply,← he,(V.mesh.T i).rightInverse hx]
    obtain ⟨y,hy,rfl⟩ := (show x ∈ V.home '' (R.mesh.T i).cell from hx)
    have ha' : a (V.home y) = (R.mesh.T i).inverse y := by
      change (V.lift.changeRef i).symm (e.symm _) = _
      rw [he']
      exact (congrArg (V.lift.changeRef i).symm (V.lift.coordinate i y hy).symm).trans
        ((V.lift.changeRef i).symm_apply_apply _)
    rw [ha',Homeomorph.symm_apply_apply]
    exact ⟨(R.mesh.T i).mapsInverse hy,(R.mesh.T i).rightInverse hy⟩
  have hc : ContDiff ℝ 2 (cut X.B).symm := (smooth_inv X.B _ _).of_le (WithTop.coe_le_coe.mpr (le_top (a:=(2 : ℕ∞))))
  refine ⟨(cut X.B).symm ∘ (R.mesh.T i).forward ∘ a,?_,?_⟩
  · intro x hx
    exact congrArg (cut X.B).symm (pull x hx).2
  intro x hx
  exact hc.contDiffAt.comp x ((hr i _ (pull x hx).1).comp x ha.contDiffAt)

end Inner
end RitzPk.FitV9.Tube.Fold
end
