import RitzMain.Geometry.SupportingFaceCover
import RitzMain.Geometry.HomotheticAnnulus
import RitzMain.Geometry.FrustumDimension
import RitzMain.Geometry.FrustumFaceIncidence

set_option autoImplicit false
open Set
open scoped Pointwise

namespace RitzMain.Geometry.Collar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def polytopeFrustumCells (V : Finset E) (a b : ℝ) : Set (Set E) :=
  radialFrustum a b '' properSupportingFaces (convexHull ℝ (V : Set E))

theorem mem_polytopeFrustumCells (V : Finset E) (a b : ℝ) (W : Set E) :
    W ∈ polytopeFrustumCells V a b ↔
      ∃ G ∈ properSupportingFaces (convexHull ℝ (V : Set E)), radialFrustum a b G = W := Iff.rfl

theorem finite_polytopeFrustumCells (V : Finset E) (a b : ℝ) :
    (polytopeFrustumCells V a b).Finite :=
  (finite_properSupportingFaces V).image (radialFrustum a b)

theorem polytopeFrustumCells_isCompact (V : Finset E) (a b : ℝ)
    {W : Set E} (hW : W ∈ polytopeFrustumCells V a b) : IsCompact W := by
  obtain ⟨G, hG, rfl⟩ := hW
  exact isCompact_exposed_radialFrustum (V.finite_toSet.isCompact_convexHull ℝ) hG.2.2 a b

theorem polytopeFrustumCells_convex (V : Finset E) {a b : ℝ} (ha : 0 < a)
    {W : Set E} (hW : W ∈ polytopeFrustumCells V a b) : Convex ℝ W := by
  obtain ⟨G, hG, rfl⟩ := hW
  exact convex_radialFrustum ha (hG.2.2.convex (convex_convexHull ℝ _))

/-- Exact coverage of the actual closed annulus, including both radial ends. -/
theorem sUnion_polytopeFrustumCells (V : Finset E)
    (h0 : (0 : E) ∈ interior (convexHull ℝ (V : Set E)))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ⋃₀ polytopeFrustumCells V a b = homotheticAnnulus (convexHull ℝ (V : Set E)) a b := by
  have hclosed := (V.finite_toSet.isCompact_convexHull ℝ).isClosed
  have h := homotheticAnnulus_eq_iUnion_frusta (convex_convexHull ℝ _) hclosed h0
    (properSupportingFaces (convexHull ℝ (V : Set E)))
    (sUnion_properSupportingFaces_eq_frontier (convex_convexHull ℝ _) hclosed h0) ha hb
  rw [h]
  ext z
  simp only [polytopeFrustumCells, mem_sUnion, mem_image, mem_iUnion]
  constructor
  · rintro ⟨W, ⟨G, hG, rfl⟩, hz⟩
    exact ⟨G, hG, hz⟩
  · rintro ⟨G, hG, hz⟩
    exact ⟨radialFrustum a b G, ⟨G, hG, rfl⟩, hz⟩

theorem polytopeFrustumCells_prescribed_end (V : Finset E)
    (h0 : (0 : E) ∈ interior (convexHull ℝ (V : Set E)))
    {G : Set E} (hG : G ∈ properSupportingFaces (convexHull ℝ (V : Set E)))
    {a b c : ℝ} (ha : 0 < a) (hc : c ∈ Icc a b) :
    radialFrustum a b G ∩ c • frontier (convexHull ℝ (V : Set E)) = c • G :=
  proper_exposed_radialFrustum_prescribed_end (convex_convexHull ℝ _) h0 hG.2.2 hG.2.1 ha hc

theorem polytopeFrustumCells_finrank [FiniteDimensional ℝ E] (V : Finset E)
    (h0 : (0 : E) ∈ interior (convexHull ℝ (V : Set E)))
    {G : Set E} (hG : G ∈ properSupportingFaces (convexHull ℝ (V : Set E)))
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Module.finrank ℝ (affineSpan ℝ (radialFrustum a b G)).direction =
      Module.finrank ℝ (affineSpan ℝ G).direction + 1 :=
  proper_exposed_radialFrustum_finrank h0 hG.2.2 hG.1 hG.2.1 ha hab

/-- This endpoint supplies the actual finite covering family. Every input
is original polytope data; no desired collar/cover property is a parameter. -/
theorem exists_finite_convex_annulus_cover (V : Finset E)
    (h0 : (0 : E) ∈ interior (convexHull ℝ (V : Set E)))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ F : Set (Set E), F.Finite ∧
      (∀ W ∈ F, IsCompact W ∧ Convex ℝ W) ∧
      ⋃₀ F = homotheticAnnulus (convexHull ℝ (V : Set E)) a b ∧
      F = polytopeFrustumCells V a b := by
  exact ⟨polytopeFrustumCells V a b, finite_polytopeFrustumCells V a b,
    fun W hW => ⟨polytopeFrustumCells_isCompact V a b hW,
      polytopeFrustumCells_convex V ha hW⟩,
    sUnion_polytopeFrustumCells V h0 ha hb, rfl⟩

theorem polytopeFrustumCells_nonempty (V : Finset E) {a b : ℝ} (hab : a ≤ b)
    {W : Set E} (hW : W ∈ polytopeFrustumCells V a b) : W.Nonempty := by
  obtain ⟨G, hG, rfl⟩ := hW
  obtain ⟨x, hx⟩ := hG.1
  exact ⟨a • x, a, ⟨le_rfl, hab⟩, x, hx, rfl⟩

/-- Every literal overlap in the constructed family is an actual exposed
face of each participating cell, including an empty overlap. -/
theorem polytopeFrustumCells_inter_isExposed (V : Finset E)
    (h0 : (0 : E) ∈ interior (convexHull ℝ (V : Set E))) {a b : ℝ} (ha : 0 < a)
    {U W : Set E} (hU : U ∈ polytopeFrustumCells V a b)
    (hW : W ∈ polytopeFrustumCells V a b) :
    IsExposed ℝ U (U ∩ W) ∧ IsExposed ℝ W (U ∩ W) := by
  obtain ⟨G, hG, rfl⟩ := hU
  obtain ⟨H, hH, rfl⟩ := hW
  exact proper_exposed_frustum_intersection_isExposed (convex_convexHull ℝ _) h0
    hG.2.2 hG.1 hG.2.1 hH.2.2 hH.1 hH.2.1 ha

theorem polytopeFrustumCells_ends_isExposed (V : Finset E)
    (h0 : (0 : E) ∈ interior (convexHull ℝ (V : Set E)))
    {G : Set E} (hG : G ∈ properSupportingFaces (convexHull ℝ (V : Set E)))
    {a b : ℝ} (hab : a ≤ b) :
    IsExposed ℝ (radialFrustum a b G) (a • G) ∧
      IsExposed ℝ (radialFrustum a b G) (b • G) :=
  proper_exposed_radialFrustum_ends_isExposed h0 hG.2.2 hG.1 hG.2.1 hab

theorem exists_finite_face_to_face_annulus_cover (V : Finset E)
    (h0 : (0 : E) ∈ interior (convexHull ℝ (V : Set E)))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ F : Set (Set E), F.Finite ∧
      (∀ W ∈ F, W.Nonempty ∧ IsCompact W ∧ Convex ℝ W) ∧
      ⋃₀ F = homotheticAnnulus (convexHull ℝ (V : Set E)) a b ∧
      (∀ U ∈ F, ∀ W ∈ F, IsExposed ℝ U (U ∩ W) ∧ IsExposed ℝ W (U ∩ W)) ∧
      F = polytopeFrustumCells V a b := by
  exact ⟨polytopeFrustumCells V a b, finite_polytopeFrustumCells V a b,
    fun W hW => ⟨polytopeFrustumCells_nonempty V hab hW,
      polytopeFrustumCells_isCompact V a b hW, polytopeFrustumCells_convex V ha hW⟩,
    sUnion_polytopeFrustumCells V h0 ha (ha.trans_le hab),
    fun U hU W hW => polytopeFrustumCells_inter_isExposed V h0 ha hU hW, rfl⟩

end RitzMain.Geometry.Collar
