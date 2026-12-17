import RitzPk.FoldV9Order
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

namespace State
variable (O : Order R.mesh)

theorem uniform (hd : 0 < d) :
    ∃ a b κ : ℝ, 0 < a ∧ 0 < b ∧ 0 < κ ∧
      ∀ j (S : RawSubdivision R) (P : Order S.mesh) (t : Fin S.mesh.n),
        Direct O j S P t →
        a * dyadic j ≤ diam (S.mesh.T t).cell ∧
        diam (S.mesh.T t).cell ≤ b * dyadic j ∧
        0 < physicalInradius (S.mesh.T t).cell ∧
        diam (S.mesh.T t).cell / physicalInradius (S.mesh.T t).cell ≤ κ := by
  obtain ⟨a,b,κ,ha,hb,hκ,h⟩ := Grid.physical_bounds hd R O
  refine ⟨a,b,κ,ha,hb,hκ,?_⟩
  rintro j S P t ⟨N,hN,z,he,_,hc⟩
  let i := Grid.labelIndex R O N hN (S.parent t) z
  have hh : ((Grid.rawMesh R O N hN).T i).cell = (S.mesh.T t).cell := by
    rw [hc]
    have hx := (Grid.rawFixedSubdivision R O N hN).original_image i
    change (R.mesh.T (Grid.rawParent R O N hN i)).forward '' ((Grid.rawMesh R O N hN).T i).refCell =
      ((Grid.rawMesh R O N hN).T i).cell at hx
    rw [← hx]
    unfold i
    rw [Grid.labelIndex_parent,Grid.labelIndex_reference]
    rfl
  have hs : dyadic j = (N:ℝ)⁻¹ := by rw [he]; simp [dyadic,inv_pow]
  rw [← hh,hs]
  exact h N hN ((Grid.enumeration R.mesh O N hN).symm i)

end State
end RitzPk.FitV9.Tube.Fold
end
