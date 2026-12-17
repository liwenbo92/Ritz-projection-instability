import RitzMain.Geometry.ExposedFaceFrustum
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
The actual affine dimension of a nonempty proper exposed-face frustum.

Two distinct prescribed radial ends generate zero in the affine span. The
frustum therefore spans exactly the linear span of its original face. An
actually constructed normalized exposing functional excludes zero from the
face's affine span, so adding the radial direction increases dimension by one.
The whole polytope and empty face are not included in the final endpoint.
-/

set_option autoImplicit false
open Set
open scoped Pointwise

namespace RitzMain.Geometry.Collar
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The two actual radial ends generate zero as an affine combination. -/
theorem zero_mem_affineSpan_radialFrustum {G : Set E} (hne : G.Nonempty)
    {a b : ℝ} (hab : a < b) : (0 : E) ∈ affineSpan ℝ (radialFrustum a b G) := by
  obtain ⟨x, hx⟩ := hne
  let s := affineSpan ℝ (radialFrustum a b G)
  have hax : a • x ∈ s := mem_affineSpan ℝ
    (show a • x ∈ radialFrustum a b G from ⟨a, ⟨le_rfl, hab.le⟩, x, hx, rfl⟩)
  have hbx : b • x ∈ s := mem_affineSpan ℝ
    (show b • x ∈ radialFrustum a b G from ⟨b, ⟨hab.le, le_rfl⟩, x, hx, rfl⟩)
  have h := s.smul_vsub_vadd_mem (-a / (b - a)) hbx hax hax
  simp only [vsub_eq_sub, vadd_eq_add] at h
  rw [← sub_smul, smul_smul, div_mul_cancel₀ _ (sub_pos.mpr hab).ne'] at h
  simpa only [neg_smul, neg_add_cancel] using h

/-- This affine-span identity is derived from the literal radial set, with
no dimension or supporting-hyperplane assumption. -/
theorem affineSpan_radialFrustum_eq_insert_zero {G : Set E} (hne : G.Nonempty)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    affineSpan ℝ (radialFrustum a b G) = affineSpan ℝ (insert 0 G) := by
  apply le_antisymm
  · apply affineSpan_le.mpr
    rintro _ ⟨r, _hr, x, hx, rfl⟩
    have hz : (0 : E) ∈ affineSpan ℝ (insert 0 G) := mem_affineSpan ℝ (mem_insert 0 G)
    have hxs : x ∈ affineSpan ℝ (insert 0 G) := mem_affineSpan ℝ (mem_insert_of_mem 0 hx)
    apply (AffineSubspace.mem_coe (r • x) (affineSpan ℝ (insert 0 G))).mpr
    simpa only [vsub_eq_sub, sub_zero, vadd_eq_add, add_zero] using
      (affineSpan ℝ (insert 0 G)).smul_vsub_vadd_mem r hxs hz hz
  · apply affineSpan_le.mpr
    rintro x (rfl | hx)
    · exact zero_mem_affineSpan_radialFrustum hne hab
    · have hz := zero_mem_affineSpan_radialFrustum hne hab
      have hax : a • x ∈ affineSpan ℝ (radialFrustum a b G) := mem_affineSpan ℝ
        (show a • x ∈ radialFrustum a b G from ⟨a, ⟨le_rfl, hab.le⟩, x, hx, rfl⟩)
      apply (AffineSubspace.mem_coe x (affineSpan ℝ (radialFrustum a b G))).mpr
      simpa only [vsub_eq_sub, sub_zero, vadd_eq_add, add_zero, smul_smul,
        inv_mul_cancel₀ ha.ne', one_smul] using
        (affineSpan ℝ (radialFrustum a b G)).smul_vsub_vadd_mem a⁻¹ hax hz hz

theorem coe_affineSpan_radialFrustum_eq_span {G : Set E} (hne : G.Nonempty)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (affineSpan ℝ (radialFrustum a b G) : Set E) = (Submodule.span ℝ G : Set E) := by
  rw [affineSpan_radialFrustum_eq_insert_zero hne ha hab, affineSpan_insert_zero]

theorem affineSpan_radialFrustum_eq_linear_span {G : Set E} (hne : G.Nonempty)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    affineSpan ℝ (radialFrustum a b G) = (Submodule.span ℝ G).toAffineSubspace := by
  apply SetLike.coe_injective
  exact coe_affineSpan_radialFrustum_eq_span hne ha hab

/-- An actual level-one functional remains one on the affine span. -/
theorem zero_not_mem_affineSpan_of_level_one {G : Set E} (l : E →ₗ[ℝ] ℝ)
    (hlevel : ∀ x ∈ G, l x = 1) : (0 : E) ∉ affineSpan ℝ G := by
  intro hz
  have hagree : G.EqOn l.toAffineMap (AffineMap.const ℝ E (1 : ℝ)) := fun x hx => hlevel x hx
  have h := AffineMap.eqOn_affineSpan hagree hz
  change l 0 = 1 at h
  rw [map_zero] at h
  exact zero_ne_one h

variable [FiniteDimensional ℝ E]

/-- For a nonempty face affine span that excludes zero, adjoining zero adds
exactly one genuine vector-space dimension. -/
theorem finrank_affineSpan_insert_zero {G : Set E} (hne : G.Nonempty)
    (hzero : (0 : E) ∉ affineSpan ℝ G) :
    Module.finrank ℝ (affineSpan ℝ (insert 0 G)).direction =
      Module.finrank ℝ (affineSpan ℝ G).direction + 1 := by
  obtain ⟨x, hx⟩ := hne
  have hxspan : x ∈ affineSpan ℝ G := mem_affineSpan ℝ hx
  have hdir : (0 : E) - x ∉ (affineSpan ℝ G).direction := by
    intro hv
    apply hzero
    simpa only [vadd_eq_add, sub_add_cancel] using
      AffineSubspace.vadd_mem_of_mem_direction hv hxspan
  rw [← affineSpan_insert_affineSpan ℝ (0 : E) G,
    AffineSubspace.direction_affineSpan_insert hxspan]
  rw [vsub_eq_sub, sup_comm]
  exact Submodule.finrank_sup_span_singleton hdir

theorem finrank_affineSpan_radialFrustum {G : Set E} (hne : G.Nonempty)
    (hzero : (0 : E) ∉ affineSpan ℝ G) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Module.finrank ℝ (affineSpan ℝ (radialFrustum a b G)).direction =
      Module.finrank ℝ (affineSpan ℝ G).direction + 1 := by
  rw [affineSpan_radialFrustum_eq_insert_zero hne ha hab]
  exact finrank_affineSpan_insert_zero hne hzero

/-- The normalized support and its radial transversality are constructed
from the original proper exposed face, rather than supplied as dimension data. -/
theorem proper_exposed_radialFrustum_finrank {P G : Set E}
    (h0 : (0 : E) ∈ interior P) (hG : IsExposed ℝ P G)
    (hne : G.Nonempty) (hproper : G ≠ P) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Module.finrank ℝ (affineSpan ℝ (radialFrustum a b G)).direction =
      Module.finrank ℝ (affineSpan ℝ G).direction + 1 := by
  obtain ⟨l, _hlne, _hlbound, hl⟩ := exists_normalized_exposing_functional h0 hG hne hproper
  have hlevel : ∀ x ∈ G, l.toLinearMap x = 1 := by
    intro x hx
    rw [hl] at hx
    exact hx.2
  exact finrank_affineSpan_radialFrustum hne
    (zero_not_mem_affineSpan_of_level_one l.toLinearMap hlevel) ha hab

theorem proper_exposed_frustum_hull_finrank {P G : Set E}
    (hP : Convex ℝ P) (h0 : (0 : E) ∈ interior P) (hG : IsExposed ℝ P G)
    (hne : G.Nonempty) (hproper : G ≠ P) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Module.finrank ℝ (affineSpan ℝ (convexHull ℝ (a • G ∪ b • G))).direction =
      Module.finrank ℝ (affineSpan ℝ G).direction + 1 := by
  rw [← exposed_radialFrustum_eq_convexHull hP hG ha hab.le]
  exact proper_exposed_radialFrustum_finrank h0 hG hne hproper ha hab

end
end RitzMain.Geometry.Collar
