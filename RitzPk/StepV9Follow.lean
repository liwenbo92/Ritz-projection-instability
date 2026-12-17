import RitzPk.StepV9Metrics
import RitzPk.StepV9Grids
import RitzPk.Completion.Public.QualitativeR64Run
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
namespace Prices
variable (U : Prices D G) (hi : I.support ⊆ (B : Set (E (n+1)))) (P : Parameters)
  {q s g : ℕ} {err : ℝ → ℝ} (W : Levels q err s g)

theorem descend {i j m r m' r' : ℕ} {Y : Cursor U i m r} {Z : Stage U hi P j m' r'}
    (e : Edge Y Z) (hy : OrderedFollows I r Y.site.subdivision Y.site.order) :
    OrderedFollows I r' Z.site.subdivision Z.site.order := by
  obtain ⟨a,b,rfl,rfl,ha,hab,J,hJ⟩ := e.history
  rw [eq_of_heq hJ]
  intro t ht
  change Y.site.subdivision.parent (J.parent D j t) ≠ I.subdivision.parent I.cell at ht
  have hn : J.parent D j t ≠ Y.site.active := fun h => ht (by rw [h,Y.site.parent_eq])
  obtain ⟨i,he,hc⟩ := hy _ ht
  obtain ⟨v,σ,hv⟩ := J.inherited D j hn
  refine ⟨i,he,?_⟩
  change Chain _ _ (orderedReferenceBasis (J.output D j) (J.result D j).order t)
  rw [hv]
  refine hc.step b (G.gap_pos.trans_le (ha.trans hab)) ⟨(v,σ),?_⟩
  intro l
  let A := orderedReferenceBasis Y.site.subdivision.mesh Y.site.order (J.parent D j t)
  have hsub := (J.grid.trans (J.filled D j)).referenceInto t
  change ((J.output D j).T t).refCell ⊆ (Y.site.subdivision.mesh.T (J.parent D j t)).refCell at hsub
  rw [← orderedReferenceBasis_hull (J.output D j) (J.result D j).order, hv,
      ← orderedReferenceBasis_hull _ Y.site.order] at hsub
  have hx := hsub (subset_convexHull ℝ _ (mem_range_self l))
  unfold affineBasisHull at hx
  rw [← macroReferenceMap_image_orderedUnitSimplex,macroGridCellBasis_apply] at hx
  obtain ⟨x,hx,he⟩ := hx
  exact (macroReferenceMap_injective A he) ▸ hx

variable (hs : G.gap ≤ s) (hg : G.gap ≤ g)

theorem follows (j : ℕ) : OrderedFollows I (W.r j)
    (U.raw hi P W hs hg j) (U.stream hi P W hs hg j).site.order := by
  induction j with
  | zero =>
    have h := advance hi P (Cursor.start U) 0 le_rfl (fun _ => Cursor.start_floor U)
      (W.m 0) (W.r 0) (hs.trans W.ready) (W.before 0)
      (W.m 0) (W.r 0) (Nat.zero_add _) (Nat.zero_add _)
    exact U.descend hi P (Classical.choice h.choose_spec) (follows_start I)
  | succ j ih => exact U.descend hi P (U.edge hi P W hs hg j) ih

end Prices
end RitzPk.Completion.Public.PolynomialHistory.Centered
