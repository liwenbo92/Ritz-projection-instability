import RitzMain.Geometry.RadialFrustum
import Mathlib.Analysis.Convex.Exposed

/-!
Frusta of actual nonempty proper supporting faces.

`IsExposed` is mathlib's literal set of maximizers of a continuous linear
functional. A proper exposed face lies in the actual frontier, and zero in
the interior gives a constructed positive supporting value. The normalized
support, radial uniqueness and frustum intersections are proved, not inputs.
No prescribed-end triangulation or dimension formula is asserted here.
-/

set_option autoImplicit false
open Set
open scoped Pointwise

namespace RitzMain.Geometry.Collar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem proper_exposed_exists_nonzero_functional {P G : Set E}
    (hG : IsExposed ℝ P G) (hne : G.Nonempty) (hproper : G ≠ P) :
    ∃ l : E →L[ℝ] ℝ, l ≠ 0 ∧
      G = {x ∈ P | ∀ y ∈ P, l y ≤ l x} := by
  obtain ⟨l, hl⟩ := hG hne
  refine ⟨l, ?_, hl⟩
  intro hz
  apply hproper
  simpa [hz] using hl

/-- Properness prevents the zero exposing functional, whose maximizing set
would be the whole set. Openness of the actual nonzero functional then rules
out an interior maximizer. -/
theorem proper_exposed_subset_frontier {P G : Set E}
    (hG : IsExposed ℝ P G) (hproper : G ≠ P) : G ⊆ frontier P := by
  intro x hx
  obtain ⟨l, hl0, hl⟩ := proper_exposed_exists_nonzero_functional hG ⟨x, hx⟩ hproper
  have hxmax : x ∈ P ∧ ∀ y ∈ P, l y ≤ l x := by simpa only [hl, mem_setOf_eq] using hx
  refine ⟨subset_closure hxmax.1, ?_⟩
  intro hxi
  have hsub : l '' interior P ⊆ Iic (l x) := by
    rintro _ ⟨y, hy, rfl⟩
    exact hxmax.2 y (interior_subset hy)
  have hlt : l x ∈ interior (Iic (l x)) :=
    (interior_maximal hsub ((l.isOpenMap_of_ne_zero hl0) _ isOpen_interior)) ⟨x, hxi, rfl⟩
  exact (lt_irrefl (l x)) (by simpa only [interior_Iic, mem_Iio] using hlt)

/-- The supporting value is positive and is normalized to exactly one.
All geometric input concerns the original set and its actual proper face. -/
theorem exists_normalized_exposing_functional {P G : Set E}
    (h0 : (0 : E) ∈ interior P) (hG : IsExposed ℝ P G)
    (hne : G.Nonempty) (hproper : G ≠ P) :
    ∃ l : E →L[ℝ] ℝ, l ≠ 0 ∧ (∀ x ∈ P, l x ≤ 1) ∧
      G = {x ∈ P | l x = 1} := by
  obtain ⟨f, hf0, hf⟩ := proper_exposed_exists_nonzero_functional hG hne hproper
  obtain ⟨x, hx⟩ := hne
  have hxmax : x ∈ P ∧ ∀ y ∈ P, f y ≤ f x := by simpa only [hf, mem_setOf_eq] using hx
  have hsub : f '' interior P ⊆ Iic (f x) := by
    rintro _ ⟨y, hy, rfl⟩
    exact hxmax.2 y (interior_subset hy)
  have hzero : (0 : ℝ) ∈ interior (Iic (f x)) :=
    (interior_maximal hsub ((f.isOpenMap_of_ne_zero hf0) _ isOpen_interior))
      ⟨0, h0, f.map_zero⟩
  have hpos : 0 < f x := by simpa only [interior_Iic, mem_Iio] using hzero
  let l : E →L[ℝ] ℝ := (f x)⁻¹ • f
  have hlx : l x = 1 := by simp [l, hpos.ne']
  have heq (y : E) : l y = 1 ↔ f y = f x := by
    change (f x)⁻¹ * f y = 1 ↔ f y = f x
    constructor
    · intro h
      have hh := congrArg (fun z : ℝ => f x * z) h
      simpa only [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul, mul_one] using hh
    · intro h
      rw [h, inv_mul_cancel₀ hpos.ne']
  refine ⟨l, ?_, ?_, ?_⟩
  · intro hz
    have : (0 : ℝ) = 1 := by simpa [hz] using hlx
    exact zero_ne_one this
  · intro y hy
    change (f x)⁻¹ * f y ≤ 1
    rw [← div_eq_inv_mul]
    exact (div_le_one hpos).mpr (hxmax.2 y hy)
  · ext y
    rw [mem_setOf_eq, heq]
    constructor
    · intro hy
      have hymax : y ∈ P ∧ ∀ z ∈ P, f z ≤ f y := by simpa only [hf, mem_setOf_eq] using hy
      exact ⟨hymax.1, le_antisymm (hxmax.2 y hymax.1) (hymax.2 x hxmax.1)⟩
    · rintro ⟨hy, hfy⟩
      rw [hf]
      exact ⟨hy, fun z hz => hfy ▸ hxmax.2 z hz⟩

theorem exposed_radialFrustum_eq_convexHull {P G : Set E}
    (hP : Convex ℝ P) (hG : IsExposed ℝ P G) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    radialFrustum a b G = convexHull ℝ (a • G ∪ b • G) :=
  radialFrustum_eq_convexHull ha hab (hG.convex hP)

theorem isCompact_exposed_radialFrustum {P G : Set E}
    (hP : IsCompact P) (hG : IsExposed ℝ P G) (a b : ℝ) :
    IsCompact (radialFrustum a b G) :=
  isCompact_radialFrustum (hG.isCompact hP)

/-- Actual proper faces meet in the frustum of their actual intersection,
with the empty-set convention supplied by the definition. -/
theorem proper_exposed_radialFrustum_inter {P G H : Set E}
    (hP : Convex ℝ P) (h0 : (0 : E) ∈ interior P)
    (hG : IsExposed ℝ P G) (hH : IsExposed ℝ P H)
    (hGproper : G ≠ P) (hHproper : H ≠ P) {a b : ℝ} (ha : 0 < a) :
    radialFrustum a b G ∩ radialFrustum a b H = radialFrustum a b (G ∩ H) :=
  radialFrustum_inter hP h0 (proper_exposed_subset_frontier hG hGproper)
    (proper_exposed_subset_frontier hH hHproper) ha

theorem proper_exposed_frustum_hulls_inter {P G H : Set E}
    (hP : Convex ℝ P) (h0 : (0 : E) ∈ interior P)
    (hG : IsExposed ℝ P G) (hH : IsExposed ℝ P H)
    (hGproper : G ≠ P) (hHproper : H ≠ P) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    convexHull ℝ (a • G ∪ b • G) ∩ convexHull ℝ (a • H ∪ b • H) =
      convexHull ℝ (a • (G ∩ H) ∪ b • (G ∩ H)) := by
  rw [← radialFrustum_eq_convexHull ha hab (hG.convex hP),
    ← radialFrustum_eq_convexHull ha hab (hH.convex hP),
    proper_exposed_radialFrustum_inter hP h0 hG hH hGproper hHproper ha,
    radialFrustum_eq_convexHull ha hab ((hG.convex hP).inter (hH.convex hP))]

theorem proper_exposed_radialFrustum_prescribed_end {P G : Set E}
    (hP : Convex ℝ P) (h0 : (0 : E) ∈ interior P)
    (hG : IsExposed ℝ P G) (hproper : G ≠ P) {a b c : ℝ}
    (ha : 0 < a) (hc : c ∈ Icc a b) :
    radialFrustum a b G ∩ c • frontier P = c • G :=
  radialFrustum_inter_scaled_frontier hP h0 (proper_exposed_subset_frontier hG hproper) ha hc

end RitzMain.Geometry.Collar
