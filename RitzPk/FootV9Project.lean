import RitzPk.FootV9Sort
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 190000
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

theorem nondegenerate (e : (Fin (n+1)) ↪o U.face) : Function.Injective (tangent U e) := by
  let b := chainBasis (Equiv.refl (Fin n))
  let v : (Fin (n+1)) → (E (n+1)) := fun k => (e k).val
  have hv : AffineIndependent ℝ v := (M.complex.indep U.mem).comp_embedding e.toEmbedding
  let T := tangent U e
  have ha : T ∘ b = v := funext (nodal_vertex _ _)
  intro x y h
  have he : (fun j => b.coord j x) = fun j => b.coord j y := by
    apply (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ v).mp hv _ _
      (b.sum_coord_apply_eq_one x) (b.sum_coord_apply_eq_one y)
    rw [← ha,← Finset.map_affineCombination _ _ _ (b.sum_coord_apply_eq_one x),
      ← Finset.map_affineCombination _ _ _ (b.sum_coord_apply_eq_one y),
      b.affineCombination_coord_eq_self,b.affineCombination_coord_eq_self]
    exact h
  exact (b.affineCombination_coord_eq_self x).symm.trans
    ((congrArg (Finset.univ.affineCombination ℝ b) he).trans (b.affineCombination_coord_eq_self y))

def projection (A : Batch D L.G) (i : Fin A.n) :=
  (LinearMap.fst ℝ (E (n+1)) ℝ).toAffineMap.comp (A.chart i).A

theorem delete (Y : L.Start A) (hi : A.nodes i = U.nodes L.r)
    {e : (Fin (n+1)) ↪o U.face} {p : (Fin (n+1))} (he : e p = U.pivot)
    (N : ℕ) (hN : 0 < N) (z : OrderedGridCellLabel (n+1) N hN) :
    ∃ w : OrderedGridCellLabel n N hN,
      projection A i '' affineBasisHull
        (macroGridBases (orderedReferenceBasis A.fixed.mesh Y.order i) N hN z) =
      tangent U e '' convexHull ℝ (range (gridCellBasis N hN w.val.1 w.val.2)) := by
  obtain ⟨⟨v,σ⟩,had⟩ := z
  refine ⟨⟨((fun j => v (p.succAbove j)),deletePermutation p σ),orderedCellAdmissible_deleteCoordinate p N hN v σ had⟩,?_⟩
  let b := orderedReferenceBasis A.fixed.mesh Y.order i
  have hp : projection A i ∘ (macroGridCellBasis b N hN v σ) =
      tangent U e ∘ (deleteCoordinate p ∘ (gridCellBasis N hN v σ)) := by
    funext k
    rw [Function.comp_apply,projection,formula Y hi he]
    change tangent U e (deleteCoordinate p (macroReferenceInverse b
      (macroGridCellBasis b N hN v σ k))) = _
    rw [macroGridCellBasis_apply,macroReferenceInverse_map]
    rfl
  change projection A i '' convexHull ℝ (range (macroGridCellBasis b N hN v σ)) =
    tangent U e '' convexHull ℝ (range (gridCellBasis N hN
      (fun j => v (p.succAbove j)) (deletePermutation p σ)))
  rw [AffineMap.image_convexHull,← range_comp,hp,range_comp,range_comp,
    deleteCoordinate_gridCellBasis_range,AffineMap.image_convexHull]

end Foot
end RitzPk.FitV9.Tube.Fold
end
