import RitzPk.FootV9Main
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

theorem represented (S : RawSubdivision R) : Function.Surjective S.parent := by
  intro i
  have hp : volume (R.mesh.T i).cell ≠ 0 :=
    ne_of_gt ((isOpen_interior.measure_pos volume (R.mesh.interiorsNonempty i)).trans_le
      (measure_mono interior_subset))
  haveI : NeZero (volume.restrict (R.mesh.T i).cell) :=
    ⟨mt Measure.restrict_eq_zero.mp hp⟩
  obtain ⟨x,hx⟩ := (ae_containing_child R (fun _ => S) i).exists
  obtain ⟨t,ht,_⟩ := hx 0
  exact ⟨t,ht⟩

variable {X : Base D} {K : ℝ≥0}
def move (T : E (n+1) ≃ₜ E (n+1)) (Z : Height X K) :=
  ((actual X).home.trans T).symm.trans (Z.home.trans T)

structure Change (X : Base D) (O : TopologicalSpace.Opens (E (n+1)))
    (Z : Height X K) (F : E (n+1) ≃ₜ E (n+1)) : Prop where
  domain : F '' (D : Set (E (n+1))) = Z.home '' (X.B.proxy : Set (E (n+1)))
  core : EqOn F id (closure (O : Set (E (n+1))))
  upper : LipschitzWith (((1+1/2)*Height.bound X K)*(Height.bound X X.K*2)) F
  lower : LipschitzWith (((1+1/2)*Height.bound X X.K)*(Height.bound X K*2)) F.symm

theorem move_core {T : E (n+1) ≃ₜ E (n+1)} (Z : Height X K)
    (h : T '' (innerDomain X.B : Set (E (n+1))) = (O' : Set (E (n+1)))) :
    EqOn (move T Z) id (closure (O' : Set (E (n+1)))) := by
  rw [← h,← Homeomorph.image_closure]
  rintro _ ⟨x,hx,rfl⟩
  have ha : ((actual X).home.trans T) x = T x := congrArg T (fixed_cut X (actual X) hx)
  change move T Z (T x) = T x
  rw [← ha,move,Homeomorph.trans_apply,Homeomorph.symm_apply_apply,ha]
  exact congrArg T (fixed_cut X Z hx)

theorem move_domain {T : E (n+1) ≃ₜ E (n+1)} (Z : Height X K)
    (h : ∀ {b : ℝ≥0} (H : Height X b),
      H.home.trans T '' (X.B.proxy : Set (E (n+1))) = H.home '' (X.B.proxy : Set (E (n+1)))) :
    move T Z '' (D : Set (E (n+1))) = Z.home '' (X.B.proxy : Set (E (n+1))) := by
  rw [← actual_image X,← h (actual X),← h Z,image_image]
  apply image_congr
  intro x _
  exact congrArg (Z.home.trans T) (((actual X).home.trans T).symm_apply_apply x)

theorem stays (Z : Height X K) {F : E (n+1) ≃ₜ E (n+1)} (h : Change X O' Z F)
    (Y : L.Start A) (S : RawSubdivision A.fixed) (t : Fin S.mesh.n)
    (ht : S.parent t = Y.host) : EqOn F id (S.mesh.T t).cell := by
  refine h.core.mono ((S.physical_subset t).trans ?_)
  rw [ht]
  exact Y.inside.trans subset_closure

end RitzPk.FitV9.Tube.Fold
end
