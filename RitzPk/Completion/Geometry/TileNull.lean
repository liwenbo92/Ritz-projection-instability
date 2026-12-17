import RitzPk.Completion.Geometry.FixedChartTopology

/-!
# Local measure and interior facts before mesh assembly

A single chart suffices for nullity of every proper face. The second
lemma uses only a positive physical inradius and nonemptiness.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open Set Metric MeasureTheory
open scoped NNReal

/-- The chart need only be Lipschitz on its own closed simplex. -/
theorem tile_face_null {d : ℕ} (T : MappedCell d)
    (b : AffineBasis (Fin (d+1)) ℝ (E d))
    (hb : convexHull ℝ (Set.range b) = T.refCell) {K : ℝ≥0}
    (hl : LipschitzOnWith K T.forward T.refCell)
    (s : Finset (Fin (d+1))) (hs : s ≠ Finset.univ) :
    volume (T.forward '' convexHull ℝ (b '' (s : Set (Fin (d+1))))) = 0 := by
  have hsub : convexHull ℝ (b '' (s : Set (Fin (d+1)))) ⊆ T.refCell := by
    rw [← hb]
    exact convexHull_mono (image_subset_range _ _)
  have hfront : convexHull ℝ (b '' (s : Set (Fin (d+1)))) ⊆ frontier T.refCell := by
    intro x hx
    refine ⟨subset_closure (hsub hx),?_⟩
    intro hi
    have hpos : ∀ j, 0 < b.coord j x := by
      rw [← hb,b.interior_convexHull] at hi
      exact hi
    apply hs
    apply Finset.eq_univ_of_forall
    intro j
    by_contra hj
    exact (hpos j).ne' (RitzMain.Geometry.OrderedRefinement.coord_eq_zero_on_vertex_face b (s : Set (Fin (d+1))) hx hj)
  have hc : Convex ℝ T.refCell := by rw [← hb]; exact convex_convexHull ℝ _
  exact Host.chart_image_null T hl hsub (measure_mono_null hfront (hc.addHaar_frontier volume))

/-- A positive supremum forces at least one positive inscribed radius,
without compactness of the set of centers or attainment of the supremum. -/
theorem tile_interior_nonempty {d : ℕ} (T : MappedCell d) (hne : T.cell.Nonempty)
    (hr : 0 < physicalInradius T.cell) : (interior T.cell).Nonempty := by
  have hex : ∃ r ∈ inscribedRadii T.cell, 0 < r := by
    by_contra! h
    exact (not_le_of_gt hr) (csSup_le (inscribedRadii_nonempty hne) h)
  obtain ⟨r,⟨_,z,hz⟩,hr'⟩ := hex
  exact ⟨z,interior_maximal (ball_subset_closedBall.trans hz) isOpen_ball
    (mem_ball_self hr')⟩

end RitzPk.Completion.Geometry
