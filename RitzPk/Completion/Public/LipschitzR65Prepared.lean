import RitzPk.Completion.Public.LipschitzR65Grid
import RitzPk.Completion.Public.LipschitzR65ReparamMesh
import RitzPk.Completion.Public.LipschitzR65Raw
import RitzPk.Completion.Public.LipschitzR65Slope

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.Annular
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Filter
open RitzMain.Geometry.OrderedRefinement
open RitzPk.Completion.Geometry PersistentReference QualitativeFlow
open scoped Classical Topology NNReal

variable {l : ℕ} {Ω : TopologicalSpace.Opens (E (l+1))}
  {P : FixedFlowHeight Ω} {Q : SurfaceP1Hierarchy P.proxy} {D : ℝ}

structure Placed (X : OrderedBase P Q D) (m : ℕ) (hm : 0 < m)
    (h : E (l+1) → ℝ → ℝ) (K : ℝ) (H : Reparam P h K) : Prop where
  classify : ∀ p : Fin (X.cutting m hm).R.mesh.n,
    let R := H.realization (X.cutting m hm).R
    let O := H.order (X.cutting m hm).R (X.cutting m hm).O
    let T := R.mesh.T p
    let b := orderedReferenceBasis R.mesh O p
    (∃ S : MappedCell (l+1), Core P D S ∧ S ∈ range X.R.mesh.T ∧ T.refCell ⊆ S.refCell ∧
      EqOn T.forward S.forward T.refCell) ∨
    (T.cell ⊆ slab P Q m 0 ∧ BodySloped P Q T.forward T.refCell) ∨
    ∃ j : Fin (l+1), Depth P Q m b T.forward j ∧
      ∀ (n : ℕ) (q : OrderedGridCellLabel (l+1) (2^n) (pow_pos (by norm_num) n)),
        (q.val.1 j).val = 1 →
        BodySloped P Q T.forward (affineBasisHull (Grid.bases R.mesh O p (2^n)
          (pow_pos (by norm_num) n) q))

structure Prepared (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy) (D : ℝ) where
  X : OrderedBase P Q D
  K : ℝ
  producer : ∀ᶠ m in atTop, ∃ (hm : 0 < m) (h : E (l+1) → ℝ → ℝ) (H : Reparam P h K),
    Placed X m hm h K H

end RitzPk.Completion.Public.Annular
