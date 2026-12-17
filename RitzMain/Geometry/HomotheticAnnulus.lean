import RitzMain.Geometry.RadialFrustum

/-!
Actual coverage of the closed homothetic annulus by radial frontier frusta.
The set is the outer scaled body minus the interior of the inner scaled body.
All radial representations and their gauge bounds are proved. A triangulation
and prescribed-end collar still require separate construction.
-/

set_option autoImplicit false
open Set
open scoped Pointwise

namespace RitzMain.Geometry.Collar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def homotheticAnnulus (P : Set E) (a b : ℝ) : Set E := b • P \ interior (a • P)

theorem mem_scaled_body_iff_gauge_le {P : Set E} (hP : Convex ℝ P)
    (hclosed : IsClosed P) (h0 : (0 : E) ∈ interior P)
    {c : ℝ} (hc : 0 < c) (z : E) : z ∈ c • P ↔ gauge P z ≤ c := by
  have hmem : gauge P (c⁻¹ • z) ≤ 1 ↔ c⁻¹ • z ∈ P := by
    simpa only [hclosed.closure_eq] using
      (gauge_le_one_iff_mem_closure (x := c⁻¹ • z) hP (mem_interior_iff_mem_nhds.mp h0))
  rw [mem_smul_set_iff_inv_smul_mem₀ hc.ne', ← hmem]
  rw [gauge_smul_of_nonneg (inv_nonneg.mpr hc.le), smul_eq_mul, ← div_eq_inv_mul]
  exact div_le_one hc

theorem mem_interior_scaled_body_iff_gauge_lt {P : Set E} (hP : Convex ℝ P)
    (h0 : (0 : E) ∈ interior P) {c : ℝ} (hc : 0 < c) (z : E) :
    z ∈ interior (c • P) ↔ gauge P z < c := by
  rw [interior_smul₀ hc.ne', mem_smul_set_iff_inv_smul_mem₀ hc.ne',
    ← gauge_lt_one_iff_mem_interior hP (mem_interior_iff_mem_nhds.mp h0),
    gauge_smul_of_nonneg (inv_nonneg.mpr hc.le), smul_eq_mul, ← div_eq_inv_mul]
  exact div_lt_one hc

theorem mem_homotheticAnnulus_iff {P : Set E} (hP : Convex ℝ P)
    (hclosed : IsClosed P) (h0 : (0 : E) ∈ interior P)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (z : E) :
    z ∈ homotheticAnnulus P a b ↔ gauge P z ∈ Icc a b := by
  simp only [homotheticAnnulus, mem_sdiff, mem_scaled_body_iff_gauge_le hP hclosed h0 hb,
    mem_interior_scaled_body_iff_gauge_lt hP h0 ha, not_lt, mem_Icc, and_comm]

/-- The actual gauge-normalized vector lies on the original frontier. -/
theorem inv_gauge_smul_mem_frontier {P : Set E} (hP : Convex ℝ P)
    (h0 : (0 : E) ∈ interior P) {z : E} (hz : 0 < gauge P z) :
    (gauge P z)⁻¹ • z ∈ frontier P := by
  apply (gauge_eq_one_iff_mem_frontier hP (mem_interior_iff_mem_nhds.mp h0)).mp
  rw [gauge_smul_of_nonneg (inv_nonneg.mpr hz.le), smul_eq_mul, inv_mul_cancel₀ hz.ne']

theorem radialFrustum_frontier_eq_homotheticAnnulus {P : Set E}
    (hP : Convex ℝ P) (hclosed : IsClosed P) (h0 : (0 : E) ∈ interior P)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    radialFrustum a b (frontier P) = homotheticAnnulus P a b := by
  ext z
  rw [mem_homotheticAnnulus_iff hP hclosed h0 ha hb]
  constructor
  · exact gauge_mem_Icc_of_mem_radialFrustum hP h0 Subset.rfl ha
  · intro hz
    have hpos : 0 < gauge P z := ha.trans_le hz.1
    refine ⟨gauge P z, hz, (gauge P z)⁻¹ • z,
      inv_gauge_smul_mem_frontier hP h0 hpos, ?_⟩
    rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

theorem radialFrustum_sUnion (a b : ℝ) (F : Set (Set E)) :
    radialFrustum a b (⋃₀ F) = ⋃ G ∈ F, radialFrustum a b G := by
  ext z
  constructor
  · rintro ⟨r, hr, x, hx, hrx⟩
    obtain ⟨G, hG, hxG⟩ := mem_sUnion.mp hx
    exact mem_iUnion.mpr ⟨G, mem_iUnion.mpr ⟨hG, r, hr, x, hxG, hrx⟩⟩
  · intro hz
    obtain ⟨G, hz⟩ := mem_iUnion.mp hz
    obtain ⟨hG, r, hr, x, hxG, hrx⟩ := mem_iUnion.mp hz
    exact ⟨r, hr, x, mem_sUnion.mpr ⟨G, hG, hxG⟩, hrx⟩

/-- A cover of the original actual frontier gives coverage of the whole
closed annulus. The later supporting-face construction supplies this cover. -/
theorem homotheticAnnulus_eq_iUnion_frusta {P : Set E}
    (hP : Convex ℝ P) (hclosed : IsClosed P) (h0 : (0 : E) ∈ interior P)
    (F : Set (Set E)) (hF : ⋃₀ F = frontier P)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    homotheticAnnulus P a b = ⋃ G ∈ F, radialFrustum a b G := by
  rw [← radialFrustum_frontier_eq_homotheticAnnulus hP hclosed h0 ha hb, ← hF,
    radialFrustum_sUnion]

end RitzMain.Geometry.Collar
