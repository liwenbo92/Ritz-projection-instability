import RitzMain.Geometry.ChainSimplexCoordinates
import Mathlib.Data.Fin.Tuple.Sort

/-!
Common-face intersections for two chain simplices in one cube.

A positive finite-difference weight identifies its chain vertex with a strict
superlevel indicator of the represented point. Every ordering of the point
realizes that indicator as one of its own chain vertices. The reconstruction
therefore uses only common vertices. This is uniformly finite-dimensional,
including dimension zero, and proves no cross-cube or macro-face statement.
-/

set_option autoImplicit false
open Set Finset
open scoped BigOperators

namespace RitzMain.Geometry.OrderedRefinement

/-- A positive actual coordinate weight makes its chain vertex a strict
superlevel indicator, with the extended coordinates handling both endpoints. -/
theorem chainVertex_eq_superlevel_of_coordinateWeight_pos {d : ℕ}
    (σ : Equiv.Perm (Fin d)) (x : Fin d → ℝ) (k : Fin (d + 1))
    (hx : x ∈ orderedUnitSimplex σ) (hw : 0 < coordinateWeight σ x k) :
    chainVertex σ k = fun j =>
      if extendedCoordinate σ x (k.val + 1) < x j then 1 else 0 := by
  have hy := extendedCoordinate_antitone σ x hx.1 hx.2
  have hgap : extendedCoordinate σ x (k.val + 1) < extendedCoordinate σ x k.val := by
    exact sub_pos.mp hw
  ext j
  let r := σ.symm j
  have hyr : extendedCoordinate σ x (r.val + 1) = x j := by
    simp only [r, extendedCoordinate_succ, Equiv.apply_symm_apply]
  have hiff : (σ.symm j).val < k.val ↔ extendedCoordinate σ x (k.val + 1) < x j := by
    constructor
    · intro hr
      have hindex : r.val + 1 ≤ k.val := by dsimp only [r]; omega
      have hy' := hy hindex
      rw [hyr] at hy'
      exact lt_of_lt_of_le hgap hy'
    · intro ha
      by_contra hr
      have hindex : k.val + 1 ≤ r.val + 1 := by dsimp only [r]; omega
      have hy' := hy hindex
      rw [hyr] at hy'
      exact (not_lt_of_ge hy') ha
  simp only [chainVertex, hiff]

/-- A strict superlevel indicator of an antitone tuple is an actual chain
vertex. Its prefix length is constructed by counting the superlevel positions. -/
theorem exists_chainVertex_eq_superlevel {d : ℕ} (τ : Equiv.Perm (Fin d))
    (x : Fin d → ℝ) (hτ : Antitone (x ∘ τ)) (a : ℝ) :
    ∃ l : Fin (d + 1), chainVertex τ l = fun j => if a < x j then 1 else 0 := by
  classical
  let s := Finset.univ.filter (fun i : Fin d => a < x (τ i))
  have hs : s.card ≤ d := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_filter_le (Finset.univ : Finset (Fin d)) (fun i => a < x (τ i))
  let l : Fin (d + 1) := ⟨s.card, Nat.lt_succ_of_le hs⟩
  refine ⟨l, ?_⟩
  ext j
  have hiff : (τ.symm j).val < l.val ↔ a < x j := by
    simpa only [l, s, Function.comp_apply, Equiv.apply_symm_apply] using
      (Tuple.lt_card_gt_iff_apply_gt_of_antitone
        (f := x ∘ τ) (j := τ.symm j) (a := a) hτ)
  simp only [chainVertex, hiff]

/-- Every positive-weight vertex in the actual reconstruction of a common
point is a vertex of both chain simplices. -/
theorem chainVertex_mem_common_range_of_coordinateWeight_pos {d : ℕ}
    (σ τ : Equiv.Perm (Fin d)) (x : Fin d → ℝ) (k : Fin (d + 1))
    (hxσ : x ∈ orderedUnitSimplex σ) (hxτ : x ∈ orderedUnitSimplex τ)
    (hw : 0 < coordinateWeight σ x k) :
    chainVertex σ k ∈ range (chainVertex σ) ∩ range (chainVertex τ) := by
  refine ⟨mem_range_self k, ?_⟩
  obtain ⟨l, hl⟩ := exists_chainVertex_eq_superlevel τ x hxτ.2
    (extendedCoordinate σ x (k.val + 1))
  exact ⟨l, hl.trans (chainVertex_eq_superlevel_of_coordinateWeight_pos σ x k hxσ hw).symm⟩

/-- Two chain simplices in the same cube intersect in exactly the convex hull
of their common vertices, in every dimension and for arbitrary permutations. -/
theorem convexHull_chainVertex_inter {d : ℕ} (σ τ : Equiv.Perm (Fin d)) :
    convexHull ℝ (range (chainVertex σ)) ∩ convexHull ℝ (range (chainVertex τ)) =
      convexHull ℝ (range (chainVertex σ) ∩ range (chainVertex τ)) := by
  ext x
  constructor
  · rintro ⟨hxσ, hxτ⟩
    have hσ := convexHull_chainVertex_subset_orderedUnitSimplex σ hxσ
    have hτ := convexHull_chainVertex_subset_orderedUnitSimplex τ hxτ
    have hw : ∀ k, 0 ≤ coordinateWeight σ x k :=
      coordinateWeight_nonneg σ x hσ.1 hσ.2
    have hmem := (convex_convexHull ℝ
      (range (chainVertex σ) ∩ range (chainVertex τ))).finsum_mem
      (w := coordinateWeight σ x) (z := chainVertex σ) hw
      (by simpa only [finsum_eq_sum_of_fintype] using coordinateWeight_sum σ x)
      (fun k hk => subset_convexHull ℝ _
        (chainVertex_mem_common_range_of_coordinateWeight_pos σ τ x k hσ hτ
          ((hw k).lt_of_ne' hk)))
    simpa only [finsum_eq_sum_of_fintype, coordinateWeight_chainVertex_sum] using hmem
  · intro hx
    exact ⟨convexHull_mono Set.inter_subset_left hx,
      convexHull_mono Set.inter_subset_right hx⟩

end RitzMain.Geometry.OrderedRefinement
