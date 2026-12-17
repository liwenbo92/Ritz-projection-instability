import RitzPk.FootV9Vertex
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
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
namespace Foot

variable {i : Fin A.n} {U : Steps.Tile M m}

theorem sorted (Y : L.Start A) (hi : A.nodes i = U.nodes L.r)
    {e : (Fin (n+1)) ↪o U.face} {p : (Fin (n+1))} (he : e p = U.pivot) (k : (Fin (n+2))) :
    (A.chart i).A (orderedReferenceBasis A.fixed.mesh Y.order i k) = point L.r U e p k := by
  have hx (l : (Fin (n+2))) : point L.r U e p l ∈ range ((A.chart i).A ∘ (A.chart i).T.basis) := by
    rw [(A.chart i).vertices,hi]
    exact corner he _ _
  choose pick hp using hx
  have hm (l : (Fin (n+2))) : point L.r U e p l ∈ L.band := by
    apply L.sub U
    rw [← L.stair]
    exact subset_convexHull ℝ _ (corner he _ _)
  have hcode (l : (Fin (n+2))) : L.label (FixedChart.physicalVertex A.fixed.mesh i (pick l)) =
      toLex ((point L.r U e p l).1,-(point L.r U e p l).2) := by
    have hb := (A.chart i).agrees (FixedChart.reference_vertex_mem A.fixed.mesh i (pick l))
    have hc : (A.chart i).A (A.fixed.mesh.vertices i (pick l)) = point L.r U e p l := hp l
    change L.label ((A.chart i).T.T.forward _) = _
    rw [hb,Function.comp_apply,hc,L.eq (hm l),L.lab (hm l)]
  let f := (Y.order.permutation i).symm ∘ pick
  have hf : StrictMono f := by
    intro k l h
    apply (Y.order.strictMono i).lt_iff_lt.mp
    simp only [f,Function.comp_apply,Equiv.apply_symm_apply]
    apply Y.columns
    rw [hcode,hcode]
    exact increasing L.pos U e p h
  let g : (Fin (n+2)) ↪o (Fin (n+2)) := OrderEmbedding.ofStrictMono f hf
  have h := congrArg (Y.order.permutation i) (show f k = k from finOrderEmbedding_apply_eq g k)
  simp only [f,Function.comp_apply,Equiv.apply_symm_apply] at h
  rw [orderedReferenceBasis_apply,← h]
  exact hp k

def tangent (U : Steps.Tile M m) (e : (Fin (n+1)) ↪o U.face) :=
  nodal (chainBasis (Equiv.refl (Fin n))) (fun k => (e k).val)

theorem formula (Y : L.Start A) (hi : A.nodes i = U.nodes L.r)
    {e : (Fin (n+1)) ↪o U.face} {p : (Fin (n+1))} (he : e p = U.pivot) :
    (LinearMap.fst ℝ (E (n+1)) ℝ).toAffineMap.comp (A.chart i).A =
      (tangent U e).comp ((InitialStair.deletion p).toAffineMap.comp
        (macroReferenceInverse (orderedReferenceBasis A.fixed.mesh Y.order i))) := by
  let b := orderedReferenceBasis A.fixed.mesh Y.order i
  apply AffineMap.ext_on b.tot
  rintro _ ⟨k,rfl⟩
  change ((A.chart i).A (b k)).1 = tangent U e (deleteCoordinate p (macroReferenceInverse b (b k)))
  have hh : deleteCoordinate p (chainVertex (Equiv.refl _) k) =
      chainVertex (Equiv.refl _) (p.predAbove k) := by
    ext a
    simp only [chainVertex,deleteCoordinate,Equiv.refl_symm,Equiv.refl_apply,
      succAbove_val_lt_iff_lt_predAbove]
    split_ifs <;> rfl
  rw [macroReferenceInverse_vertex,hh,show (A.chart i).A (b k) = _ from sorted Y hi he k]
  exact (nodal_vertex (chainBasis (Equiv.refl (Fin n))) (fun k => (e k).val)
    (p.predAbove k)).symm

end Foot
end RitzPk.FitV9.Tube.Fold
end
