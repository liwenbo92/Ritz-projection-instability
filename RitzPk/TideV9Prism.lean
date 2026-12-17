import RitzPk.TideV9Map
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

variable {X : Base D} {K : ℝ≥0}

def Moves (Y : L.Start A) (Z : Height X K) (F : E (n+1) ≃ₜ E (n+1))
    (P : (E (n+1) × ℝ) → E (n+1)) : Prop :=
  Change X O' Z F ∧
  (∀ S : RawSubdivision A.fixed, Function.Surjective S.parent ∧
    ∀ t, S.parent t = Y.host → EqOn F id (S.mesh.T t).cell) ∧
  ∀ U : Steps.Tile M m, ∃ i : Fin A.n, A.nodes i = U.nodes L.r ∧
    ∀ S : RawSubdivision A.fixed, ∀ t, S.parent t = i →
      F '' (S.mesh.T t).cell = P '' ((A.chart i).A '' (S.mesh.T t).refCell)

theorem motion (Y : L.Start A) (Z : Height X K) (F : E (n+1) ≃ₜ E (n+1))
    (P : (E (n+1) × ℝ) → E (n+1)) (hc : Change X O' Z F)
    (he : ∀ w, F (L.chart w) = P w) : Moves Y Z F P := by
  refine ⟨hc,fun S => ⟨represented S,stays Z hc Y S⟩,?_⟩
  intro U
  obtain ⟨i,hi⟩ := Foot.indexed Y U
  refine ⟨i,hi,?_⟩
  intro S t ht
  rw [← S.original_image,ht,image_image,image_image]
  apply image_congr
  intro x hx
  have hx' := S.referenceInto t hx
  rw [ht] at hx'
  have hy : (A.chart i).A x ∈ U.cell L.r := by
    rw [← L.stair,← hi,← (A.chart i).full]
    exact mem_image_of_mem _ hx'
  exact (congrArg F (((A.chart i).agrees hx').trans (L.eq (L.sub U hy)))).trans (he _)

theorem join_motion {U : FixedRealization (innerDomain X.B)} {V : Stage U 1} (J : Join X V)
    {M : BoundaryFittedMesh V.domain} {L : Layer D _ M m}
    {A : Batch D L.G} (Y : L.Start A) (h : L.chart = J.prismMap (actual X))
    (Z : Height X K) : Moves Y Z (move J.T Z) (J.prismMap Z) := by
  refine motion Y Z _ _ ⟨move_domain Z (fun H => J.domain H),move_core Z J.core_image,
    (J.bounds Z).1.comp (J.bounds (actual X)).2,(J.bounds (actual X)).1.comp (J.bounds Z).2⟩ ?_
  intro w
  rw [h,Join.prismMap,Join.prismMap]
  exact congrArg (J.full Z) ((J.full (actual X)).symm_apply_apply _)

theorem weld_motion {B : Data D q N} {V : (projected X B).Flattening} (J : Weld X B V)
    {M : BoundaryFittedMesh V.D} {L : Layer D _ M m}
    {A : Batch D L.G} (Y : L.Start A) (h : L.chart = J.prismMap (actual X))
    (Z : Height X K) : Moves Y Z (move J.T Z) (J.prismMap Z) := by
  refine motion Y Z _ _ ⟨move_domain Z (fun H => J.domain H),move_core Z J.core_image,
    (J.bounds Z).1.comp (J.bounds (actual X)).2,(J.bounds (actual X)).1.comp (J.bounds Z).2⟩ ?_
  intro w
  rw [h,Weld.prismMap,Weld.prismMap]
  exact congrArg (J.full Z) ((J.full (actual X)).symm_apply_apply _)

end RitzPk.FitV9.Tube.Fold
end
