import RitzPk.OrbitV9Main
import RitzPk.FoldV9Main
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.Centered
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open RitzMain.Geometry.Collar
open RitzPk.Completion.Geometry RitzPk.Completion.Geometry.PersistentFixed
open RitzPk.Completion.Geometry.PersistentReference
open Set Metric MeasureTheory SeedGrid
open scoped Classical

variable {n k : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {R : FixedRealization Ω} {I : Grid.InitialReservoir R}
  {S : EnclosedSeed (n+1) k} {hk : 0 < k} {K : S.CanonicalInputs hk}

open GridLedger
variable {D : Bank I K} {G : LocalGrids I}

open QualitativeFlow RitzMain.Geometry.OrderedRefinement

theorem Uses.order {j m r m' r' : ℕ} {Y : Active I m} {Z : Active I m'}
    (e : Uses D G j r r' Y Z) (hy : OrderedFollows I r Y.subdivision Y.order) :
    OrderedFollows I r' Z.subdivision Z.order := by
  obtain ⟨a,b,rfl,rfl,ha,hab,J,hJ⟩ := e
  rw [eq_of_heq hJ]
  intro t ht
  change Y.subdivision.parent (J.parent D j t) ≠ I.subdivision.parent I.cell at ht
  have hn : J.parent D j t ≠ Y.active := fun h => ht (by rw [h,Y.parent_eq])
  obtain ⟨i,he,hc⟩ := hy _ ht
  obtain ⟨v,σ,hv⟩ := J.inherited D j hn
  refine ⟨i,he,?_⟩
  change Chain _ _ (orderedReferenceBasis (J.output D j) (J.result D j).order t)
  rw [hv]
  refine hc.step b (G.gap_pos.trans_le (ha.trans hab)) ⟨(v,σ),?_⟩
  intro l
  let A := orderedReferenceBasis Y.subdivision.mesh Y.order (J.parent D j t)
  have hsub := (J.grid.trans (J.filled D j)).referenceInto t
  change ((J.output D j).T t).refCell ⊆ (Y.subdivision.mesh.T (J.parent D j t)).refCell at hsub
  rw [← orderedReferenceBasis_hull (J.output D j) (J.result D j).order, hv,
      ← orderedReferenceBasis_hull _ Y.order] at hsub
  have hx := hsub (subset_convexHull ℝ _ (mem_range_self l))
  unfold affineBasisHull at hx
  rw [← macroReferenceMap_image_orderedUnitSimplex,macroGridCellBasis_apply] at hx
  obtain ⟨x,hx,he⟩ := hx
  exact (macroReferenceMap_injective A he) ▸ hx

theorem Recorded.inherited {m r : ℕ → ℕ} {raw : ℕ → RawSubdivision R}
    (h : Recorded I k m r raw) (j : ℕ) : Follows I (r j) (raw j) := by
  obtain ⟨S,hk,K,D,G,X,he,h0,hs⟩ := h
  have ho (i : ℕ) : OrderedFollows I (r i) (X i).subdivision (X i).order := by
    induction i with
    | zero => exact h0.order (follows_start I)
    | succ i ih => exact (hs i).order ih
  rw [← he]
  exact ⟨_,ho j⟩

end RitzPk.Completion.Public.PolynomialHistory.Centered
