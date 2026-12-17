import RitzMain.Geometry.GridCellReconstruction
import RitzMain.Geometry.ThresholdRounding
import RitzMain.Geometry.ChainSimplexIntersection
import RitzMain.Geometry.OrderedGridCoverage

/-!
Exact common-vertex hull intersections for actual grid cells in arbitrary cubes.
Local coordinates are taken at each supplied base, including alternative closed-
cell representations of boundary points. Threshold rounding identifies the
positive-weight physical vertices across both bases. No adjacency, common floor
selector, distinctness or generic-position premise is assumed.
-/

set_option autoImplicit false
open Set Finset
open scoped BigOperators

namespace RitzMain.Geometry.OrderedRefinement
noncomputable section

theorem gridCellBasis_mem_common_range_of_coordinateWeight_pos {d : ℕ}
    (n : ℕ) (hn : 0 < n) (v w : Fin d → Fin n) (σ τ : Equiv.Perm (Fin d))
    (x : Fin d → ℝ) (k : Fin (d + 1))
    (hxv : x ∈ convexHull ℝ (range (gridCellBasis n hn v σ)))
    (hxw : x ∈ convexHull ℝ (range (gridCellBasis n hn w τ)))
    (hw : 0 < coordinateWeight σ (localGridCoordinates v x) k) :
    gridCellBasis n hn v σ k ∈
      range (gridCellBasis n hn v σ) ∩ range (gridCellBasis n hn w τ) := by
  refine ⟨mem_range_self k, ?_⟩
  have hv := (mem_gridCell_iff_localOrdered n hn v σ x).mp hxv
  have hwloc := (mem_gridCell_iff_localOrdered n hn w τ x).mp hxw
  let a := extendedCoordinate σ (localGridCoordinates v x) (k.val + 1)
  have ha : 0 ≤ a ∧ a < 1 := by
    have hgap : a < extendedCoordinate σ (localGridCoordinates v x) k.val := sub_pos.mp hw
    exact ⟨(extendedCoordinate_bounds σ _ hv.1 (k.val + 1)).1,
      hgap.trans_le (extendedCoordinate_bounds σ _ hv.1 k.val).2⟩
  have hσ := chainVertex_eq_superlevel_of_coordinateWeight_pos σ
    (localGridCoordinates v x) k hv hw
  obtain ⟨l, hτ⟩ := exists_chainVertex_eq_superlevel τ (localGridCoordinates w x) hwloc.2 a
  refine ⟨l, ?_⟩
  ext j
  have hσj : chainVertex σ k j = thresholdIndicator a (localGridCoordinates v x j) :=
    congrFun hσ j
  have hτj : chainVertex τ l j = thresholdIndicator a (localGridCoordinates w x j) :=
    congrFun hτ j
  have hround := base_add_thresholdIndicator_eq (u := (v j).val) (v := (w j).val)
    (x := localGridCoordinates v x j) (y := localGridCoordinates w x j) (a := a)
    (hv.1 j) (hwloc.1 j) (localGridCoordinates_frame_eq v w x j) ha
  rw [gridCellBasis_apply_coord, gridCellBasis_apply_coord, hτj, hσj]
  exact congrArg (fun t : ℝ => t / (n : ℝ)) hround.symm

theorem convexHull_gridCellBasis_inter {d : ℕ} (n : ℕ) (hn : 0 < n)
    (v w : Fin d → Fin n) (σ τ : Equiv.Perm (Fin d)) :
    convexHull ℝ (range (gridCellBasis n hn v σ)) ∩
      convexHull ℝ (range (gridCellBasis n hn w τ)) =
    convexHull ℝ (range (gridCellBasis n hn v σ) ∩ range (gridCellBasis n hn w τ)) := by
  ext x
  constructor
  · rintro ⟨hxv, hxw⟩
    have hweights : ∀ k, 0 ≤ coordinateWeight σ (localGridCoordinates v x) k :=
      grid_coordinateWeight_nonneg n hn v σ x hxv
    have hmem := (convex_convexHull ℝ
      (range (gridCellBasis n hn v σ) ∩ range (gridCellBasis n hn w τ))).finsum_mem
      (w := coordinateWeight σ (localGridCoordinates v x)) (z := gridCellBasis n hn v σ)
      hweights (by simpa only [finsum_eq_sum_of_fintype] using grid_coordinateWeight_sum n v σ x)
      (fun k hk => subset_convexHull ℝ _
        (gridCellBasis_mem_common_range_of_coordinateWeight_pos n hn v w σ τ x k hxv hxw
          ((hweights k).lt_of_ne' hk)))
    simpa only [finsum_eq_sum_of_fintype, grid_coordinateWeight_reconstruction n hn v σ x] using hmem
  · intro hx
    exact ⟨convexHull_mono Set.inter_subset_left hx, convexHull_mono Set.inter_subset_right hx⟩

end
end RitzMain.Geometry.OrderedRefinement
