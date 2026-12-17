import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic

/-!
Actual radial frusta, their convex-hull identity, and their intersections.

For faces on the frontier of a convex set with zero in its interior, the
ordinary Minkowski gauge proves uniqueness of the radial representation.
No radial-uniqueness or frustum-intersection oracle is an input. These lemmas
are geometric dependencies of the prescribed-end collar, not a triangulation.
-/

set_option autoImplicit false
open Set
open scoped Pointwise

namespace RitzMain.Geometry.Collar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The literal union of the scaled faces at radii in the closed interval. -/
def radialFrustum (a b : ℝ) (G : Set E) : Set E :=
  {z | ∃ r ∈ Icc a b, ∃ x ∈ G, r • x = z}

theorem mem_radialFrustum {a b : ℝ} {G : Set E} {z : E} :
    z ∈ radialFrustum a b G ↔ ∃ r ∈ Icc a b, ∃ x ∈ G, r • x = z := Iff.rfl

@[simp] theorem radialFrustum_empty (a b : ℝ) : radialFrustum a b (∅ : Set E) = ∅ := by
  ext z
  simp [radialFrustum]

theorem radialFrustum_mono {a b : ℝ} {G H : Set E} (h : G ⊆ H) :
    radialFrustum a b G ⊆ radialFrustum a b H := by
  rintro z ⟨r, hr, x, hx, rfl⟩
  exact ⟨r, hr, x, h hx, rfl⟩

theorem radialFrustum_eq_image (a b : ℝ) (G : Set E) :
    radialFrustum a b G = (fun p : ℝ × E => p.1 • p.2) '' (Icc a b ×ˢ G) := by
  ext z
  constructor
  · rintro ⟨r, hr, x, hx, rfl⟩
    exact ⟨(r, x), ⟨hr, hx⟩, rfl⟩
  · rintro ⟨⟨r, x⟩, ⟨hr, hx⟩, rfl⟩
    exact ⟨r, hr, x, hx, rfl⟩

theorem isCompact_radialFrustum {a b : ℝ} {G : Set E} (hG : IsCompact G) :
    IsCompact (radialFrustum a b G) := by
  rw [radialFrustum_eq_image]
  exact (isCompact_Icc.prod hG).image (by fun_prop)

theorem convex_radialFrustum {a b : ℝ} {G : Set E}
    (ha : 0 < a) (hG : Convex ℝ G) : Convex ℝ (radialFrustum a b G) := by
  rintro _ ⟨r, hr, x, hx, rfl⟩ _ ⟨s, hs, y, hy, rfl⟩ u v hu hv huv
  let R := u * r + v * s
  have haR : a ≤ R := by dsimp [R]; nlinarith [mul_nonneg hu (sub_nonneg.mpr hr.1), mul_nonneg hv (sub_nonneg.mpr hs.1)]
  have hRb : R ≤ b := by dsimp [R]; nlinarith [mul_nonneg hu (sub_nonneg.mpr hr.2), mul_nonneg hv (sub_nonneg.mpr hs.2)]
  have hR : 0 < R := ha.trans_le haR
  have hw : u * r / R + v * s / R = 1 := by rw [← add_div]; exact div_self hR.ne'
  refine ⟨R, ⟨haR, hRb⟩, (u * r / R) • x + (v * s / R) • y,
    hG hx hy (div_nonneg (mul_nonneg hu (ha.le.trans hr.1)) hR.le)
      (div_nonneg (mul_nonneg hv (ha.le.trans hs.1)) hR.le) hw, ?_⟩
  simp only [smul_add, smul_smul]
  congr 1 <;> congr 1 <;> field_simp

/-- A convex face frustum is exactly the hull of its two prescribed ends. -/
theorem radialFrustum_eq_convexHull {a b : ℝ} {G : Set E}
    (ha : 0 < a) (hab : a ≤ b) (hG : Convex ℝ G) :
    radialFrustum a b G = convexHull ℝ (a • G ∪ b • G) := by
  apply Subset.antisymm
  · rintro z ⟨r, hr, x, hx, rfl⟩
    obtain ⟨u, v, hu, hv, huv, hrep⟩ := (Convex.mem_Icc hab).mp hr
    have hax : a • x ∈ convexHull ℝ (a • G ∪ b • G) :=
      subset_convexHull ℝ _ (Or.inl ⟨x, hx, rfl⟩)
    have hbx : b • x ∈ convexHull ℝ (a • G ∪ b • G) :=
      subset_convexHull ℝ _ (Or.inr ⟨x, hx, rfl⟩)
    have h := (convex_convexHull ℝ _) hax hbx hu hv huv
    simpa only [smul_smul, ← add_smul, hrep] using h
  · apply convexHull_min _ (convex_radialFrustum ha hG)
    rintro z (hz | hz)
    · rcases hz with ⟨x, hx, rfl⟩
      exact ⟨a, ⟨le_rfl, hab⟩, x, hx, rfl⟩
    · rcases hz with ⟨x, hx, rfl⟩
      exact ⟨b, ⟨hab, le_rfl⟩, x, hx, rfl⟩

/-- The gauge of an actual scaled frontier point is its positive scale. -/
theorem gauge_smul_frontier {P : Set E} (hP : Convex ℝ P)
    (h0 : (0 : E) ∈ interior P) {x : E} (hx : x ∈ frontier P)
    {r : ℝ} (hr : 0 ≤ r) : gauge P (r • x) = r := by
  rw [gauge_smul_of_nonneg hr, (gauge_eq_one_iff_mem_frontier hP
    (mem_interior_iff_mem_nhds.mp h0)).mpr hx, smul_eq_mul, mul_one]

/-- Radial scale and frontier point are both unique. -/
theorem frontier_radial_unique {P : Set E} (hP : Convex ℝ P)
    (h0 : (0 : E) ∈ interior P) {x y : E}
    (hx : x ∈ frontier P) (hy : y ∈ frontier P) {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (h : r • x = s • y) : r = s ∧ x = y := by
  have hrs : r = s := by
    have hg := congrArg (gauge P) h
    simpa only [gauge_smul_frontier hP h0 hx hr.le,
      gauge_smul_frontier hP h0 hy hs.le] using hg
  subst s
  refine ⟨rfl, ?_⟩
  have h' := congrArg (fun z : E => r⁻¹ • z) h
  simpa only [smul_smul, inv_mul_cancel₀ hr.ne', one_smul] using h'

/-- Literal frustum intersection, including empty shared faces. -/
theorem radialFrustum_inter {P G H : Set E} (hP : Convex ℝ P)
    (h0 : (0 : E) ∈ interior P) (hG : G ⊆ frontier P) (hH : H ⊆ frontier P)
    {a b : ℝ} (ha : 0 < a) :
    radialFrustum a b G ∩ radialFrustum a b H = radialFrustum a b (G ∩ H) := by
  apply Subset.antisymm
  · rintro z ⟨⟨r, hr, x, hx, hrx⟩, ⟨s, hs, y, hy, hsy⟩⟩
    obtain ⟨hrs, hxy⟩ := frontier_radial_unique hP h0 (hG hx) (hH hy)
      (ha.trans_le hr.1) (ha.trans_le hs.1) (hrx.trans hsy.symm)
    exact ⟨r, hr, x, ⟨hx, hxy ▸ hy⟩, hrx⟩
  · exact fun _ hz => ⟨radialFrustum_mono inter_subset_left hz,
      radialFrustum_mono inter_subset_right hz⟩

theorem gauge_mem_Icc_of_mem_radialFrustum {P G : Set E} (hP : Convex ℝ P)
    (h0 : (0 : E) ∈ interior P) (hG : G ⊆ frontier P)
    {a b : ℝ} (ha : 0 < a) {z : E} (hz : z ∈ radialFrustum a b G) :
    gauge P z ∈ Icc a b := by
  rcases hz with ⟨r, hr, x, hx, rfl⟩
  rwa [gauge_smul_frontier hP h0 (hG hx) (ha.le.trans hr.1)]

/-- The prescribed end at any allowed radius is not further subdivided by
intersection with a different radial parameter. -/
theorem radialFrustum_inter_scaled_frontier {P G : Set E} (hP : Convex ℝ P)
    (h0 : (0 : E) ∈ interior P) (hG : G ⊆ frontier P)
    {a b c : ℝ} (ha : 0 < a) (hc : c ∈ Icc a b) :
    radialFrustum a b G ∩ c • frontier P = c • G := by
  apply Subset.antisymm
  · rintro z ⟨⟨r, hr, x, hx, hrx⟩, y, hy, hcy⟩
    obtain ⟨hrc, hxy⟩ := frontier_radial_unique hP h0 (hG hx) hy
      (ha.trans_le hr.1) (ha.trans_le hc.1) (hrx.trans hcy.symm)
    exact ⟨x, hx, hrc ▸ hrx⟩
  · rintro z ⟨x, hx, rfl⟩
    exact ⟨⟨c, hc, x, hx, rfl⟩, x, hG hx, rfl⟩

end RitzMain.Geometry.Collar
