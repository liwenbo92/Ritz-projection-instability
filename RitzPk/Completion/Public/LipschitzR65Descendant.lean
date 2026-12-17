import RitzPk.Completion.Public.LipschitzR65Grid
import RitzPk.Completion.Geometry.PersistentReferenceSiblings
import RitzPk.Completion.Geometry.PlateauExterior

/-! Identify a further raw subcell in the one-shot grid without matching
the enumeration of the two finite meshes. The entire original function
is retained. Resolution one is allowed in the second refinement. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.Annular.OrderedBase
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.OrderedRefinement
open RitzPk.Completion.Geometry PersistentReference
open scoped Classical

variable {l : ℕ} {Ω : TopologicalSpace.Opens (E (l+1))}
  {P : FixedFlowHeight Ω} {Q : SurfaceP1Hierarchy P.proxy} {D : ℝ}
  (X : OrderedBase P Q D)

set_option maxHeartbeats 900000 in
theorem subcell (m : ℕ) (hm : 0 < m) (w : Fin (X.raw m).mesh.n)
    (n : ℕ) (q : OrderedGridCellLabel (l+1) (2^n) (pow_pos (by norm_num) _)) :
    ∃ i : Fin (X.raw (m+n)).mesh.n,
      ((X.raw (m+n)).mesh.T i).refCell =
        affineBasisHull (Grid.bases (X.raw m).mesh (X.order m) w
          (2^n) (pow_pos (by norm_num) _) q) ∧
      ((X.raw (m+n)).mesh.T i).forward = ((X.raw m).mesh.T w).forward := by
  let p := (X.raw m).parent w
  let b := orderedReferenceBasis X.R.mesh X.O p
  let c := orderedReferenceBasis (X.raw m).mesh (X.order m) w
  obtain ⟨N,hN,z,hz,hb⟩ := (X.chain m hm w).product
  subst N
  have hm' : 0 < 2^(m+n) := by positivity
  have total : ∃ t : OrderedGridCellLabel (l+1) (2^(m+n)) hm',
      macroGridBases c (2^n) (by positivity) q = macroGridBases b (2^(m+n)) hm' t := by
    suffices h : ∀ A (hA : 0 < A), A = 2^m * 2^n →
        ∃ t : OrderedGridCellLabel (l+1) A hA,
          macroGridBases c (2^n) (by positivity) q = macroGridBases b A hA t from
      h _ hm' (pow_add _ _ _)
    rintro A hA rfl
    change c = macroGridBases b (2^m) (by positivity) z at hb
    rw [hb]
    exact Plateau.macro_product b z q
  obtain ⟨t,ht⟩ := total
  refine ⟨Grid.labelIndex X.R X.O (2^(m+n)) hm' p t,?_,?_⟩
  · exact (Grid.labelIndex_reference X.R X.O (2^(m+n)) hm' p t).trans
      (congrArg affineBasisHull ht.symm)
  · exact (Grid.labelIndex_forward X.R X.O (2^(m+n)) hm' p t).trans
      ((X.raw m).forward_eq w).symm

end RitzPk.Completion.Public.Annular.OrderedBase
