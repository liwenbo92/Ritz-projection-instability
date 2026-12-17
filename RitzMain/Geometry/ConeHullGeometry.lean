import RitzMain.Geometry.HomotheticAnnulus
import Mathlib.Analysis.Convex.Join

/-!
Actual hulls obtained by adjoining an interior apex, here centred at zero.
Radial descriptions, intersections and convex-body coverage are proved from
the actual gauge and boundary geometry. No coned-cell intersection or coverage
conclusion is supplied as an ordinary premise.
-/

set_option autoImplicit false
open Set

namespace RitzMain.Geometry.Collar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem smul_mem_convexHull_insert_zero {S : Set E} {x : E}
    (hx : x ∈ convexHull ℝ S) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    r • x ∈ convexHull ℝ (insert 0 S) := by
  have hx' : x ∈ convexHull ℝ (insert 0 S) := convexHull_mono (subset_insert 0 S) hx
  have h0 : (0 : E) ∈ convexHull ℝ (insert 0 S) := subset_convexHull ℝ _ (mem_insert 0 S)
  have h := (convex_convexHull ℝ _) h0 hx' (sub_nonneg.mpr hr.2) hr.1 (sub_add_cancel 1 r)
  simpa only [smul_zero, zero_add] using h

/-- Separate the apex before using a positive radial coefficient. This also
handles an empty base, whose cone consists only of the apex. -/
theorem mem_convexHull_insert_zero_iff (S : Set E) (z : E) :
    z ∈ convexHull ℝ (insert 0 S) ↔
      z = 0 ∨ ∃ r ∈ Ioc (0 : ℝ) 1, ∃ x ∈ convexHull ℝ S, r • x = z := by
  constructor
  · intro hz
    obtain rfl | hS := S.eq_empty_or_nonempty
    · left
      simpa only [insert_empty_eq, convexHull_singleton, mem_singleton_iff] using hz
    rw [convexHull_insert hS, mem_convexJoin] at hz
    obtain ⟨u, hu, x, hx, v, w, hv, hw, hvw, hrep⟩ := hz
    have hu0 : u = 0 := mem_singleton_iff.mp hu
    subst u
    simp only [smul_zero, zero_add] at hrep
    by_cases hw0 : w = 0
    · left
      simpa only [hw0, zero_smul] using hrep.symm
    · right
      exact ⟨w, ⟨lt_of_le_of_ne hw (Ne.symm hw0), by linarith⟩, x, hx, hrep⟩
  · rintro (rfl | ⟨r, hr, x, hx, rfl⟩)
    · exact subset_convexHull ℝ _ (mem_insert 0 S)
    · exact smul_mem_convexHull_insert_zero hx ⟨hr.1.le, hr.2⟩

theorem zero_not_mem_boundary_hull {P S : Set E} (h0 : (0 : E) ∈ interior P)
    (hS : convexHull ℝ S ⊆ frontier P) : (0 : E) ∉ convexHull ℝ S := by
  intro hz
  exact (hS hz).2 h0

/-- Compatibility of base hulls on the actual boundary implies compatibility
of their actual cones. The common cone may consist only of the apex. -/
theorem convexHull_insert_zero_inter {P S T : Set E} (hP : Convex ℝ P)
    (h0 : (0 : E) ∈ interior P) (hS : convexHull ℝ S ⊆ frontier P)
    (hT : convexHull ℝ T ⊆ frontier P)
    (hbase : convexHull ℝ S ∩ convexHull ℝ T = convexHull ℝ (S ∩ T)) :
    convexHull ℝ (insert 0 S) ∩ convexHull ℝ (insert 0 T) =
      convexHull ℝ (insert 0 (S ∩ T)) := by
  apply Subset.antisymm
  · rintro z ⟨hzS, hzT⟩
    rcases (mem_convexHull_insert_zero_iff S z).mp hzS with hz0 | ⟨r, hr, x, hx, hrx⟩
    · rw [hz0]
      exact subset_convexHull ℝ _ (mem_insert 0 _)
    rcases (mem_convexHull_insert_zero_iff T z).mp hzT with hz0 | ⟨s, hs, y, hy, hsy⟩
    · rw [hz0]
      exact subset_convexHull ℝ _ (mem_insert 0 _)
    obtain ⟨hrs, hxy⟩ := frontier_radial_unique hP h0 (hS hx) (hT hy)
      hr.1 hs.1 (hrx.trans hsy.symm)
    have hxT : x ∈ convexHull ℝ T := hxy ▸ hy
    have hxcommon : x ∈ convexHull ℝ (S ∩ T) := by rw [← hbase]; exact ⟨hx, hxT⟩
    rw [← hrx]
    exact smul_mem_convexHull_insert_zero hxcommon ⟨hr.1.le, hr.2⟩
  · intro z hz
    constructor
    · exact convexHull_mono (by rintro x (rfl | hx); exact Or.inl rfl; exact Or.inr hx.1) hz
    · exact convexHull_mono (by rintro x (rfl | hx); exact Or.inl rfl; exact Or.inr hx.2) hz

/-- A boundary simplex meets a cone precisely in its original common base. -/
theorem convexHull_inter_insert_zero {P S T : Set E} (hP : Convex ℝ P)
    (h0 : (0 : E) ∈ interior P) (hS : convexHull ℝ S ⊆ frontier P)
    (hT : convexHull ℝ T ⊆ frontier P)
    (hbase : convexHull ℝ S ∩ convexHull ℝ T = convexHull ℝ (S ∩ T)) :
    convexHull ℝ S ∩ convexHull ℝ (insert 0 T) = convexHull ℝ (S ∩ T) := by
  apply Subset.antisymm
  · rintro z ⟨hzS, hzT⟩
    rcases (mem_convexHull_insert_zero_iff T z).mp hzT with hz0 | ⟨r, hr, x, hx, hrx⟩
    · subst z
      exact False.elim (zero_not_mem_boundary_hull h0 hS hzS)
    have hg1 : gauge P z = 1 :=
      (gauge_eq_one_iff_mem_frontier hP (mem_interior_iff_mem_nhds.mp h0)).mpr (hS hzS)
    have hgr : gauge P z = r := by rw [← hrx]; exact gauge_smul_frontier hP h0 (hT hx) hr.1.le
    have hr1 : r = 1 := hgr.symm.trans hg1
    have hxz : x = z := by simpa only [hr1, one_smul] using hrx
    have hzT' : z ∈ convexHull ℝ T := hxz ▸ hx
    rw [← hbase]
    exact ⟨hzS, hzT'⟩
  · intro z hz
    exact ⟨convexHull_mono inter_subset_left hz,
      convexHull_mono (fun x hx => Or.inr hx.2) hz⟩

/-- Every non-apex point of a compact convex body has its actual boundary
representative, with a positive coefficient at most one. -/
theorem body_radial_frontier_representation {P : Set E} (hP : Convex ℝ P)
    (hcompact : IsCompact P) (h0 : (0 : E) ∈ interior P) {z : E} (hz : z ∈ P) :
    z = 0 ∨ ∃ r ∈ Ioc (0 : ℝ) 1, ∃ x ∈ frontier P, r • x = z := by
  by_cases hz0 : z = 0
  · exact Or.inl hz0
  have hpos : 0 < gauge P z := (gauge_pos
    (absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp h0))
    (NormedSpace.isVonNBounded_of_isBounded ℝ hcompact.isBounded)).mpr hz0
  exact Or.inr ⟨gauge P z, ⟨hpos, gauge_le_one_of_mem hz⟩,
    (gauge P z)⁻¹ • z, inv_gauge_smul_mem_frontier hP h0 hpos,
    by rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]⟩

theorem convexHull_insert_frontier_eq_body {P : Set E} (hP : Convex ℝ P)
    (hcompact : IsCompact P) (h0 : (0 : E) ∈ interior P) :
    convexHull ℝ (insert 0 (frontier P)) = P := by
  apply Subset.antisymm
  · apply convexHull_min _ hP
    rintro x (rfl | hx)
    · exact interior_subset h0
    · simpa only [hcompact.isClosed.closure_eq] using hx.1
  · intro z hz
    rcases body_radial_frontier_representation hP hcompact h0 hz with rfl | ⟨r, hr, x, hx, rfl⟩
    · exact subset_convexHull ℝ _ (mem_insert 0 _)
    · exact smul_mem_convexHull_insert_zero (subset_convexHull ℝ _ hx) ⟨hr.1.le, hr.2⟩

end RitzMain.Geometry.Collar
