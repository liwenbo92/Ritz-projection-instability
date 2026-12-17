import RitzMain.Geometry.InteriorSimplexHost
import RitzMain.Geometry.FrustumPolytopeVertices
import Mathlib.Topology.Algebra.ContinuousAffineEquiv

/-!
An actual finite physical polytope cover of a simplex annulus.

The original full simplex is centred at its proved interior vertex centroid.
The constructed supporting-face frustum cover is then translated back by an
actual continuous affine equivalence. The exact covered set uses the original
closed simplex minus the interior of its actual scalar-contracted host basis.
Every cell has an explicit finite-vertex convex-hull witness. No centre,
cover, zero-interior, or triangulation oracle is a premise. Actual translated
cell intersections are also proved exposed in both incident cells.
-/

set_option autoImplicit false
open Set
open scoped Pointwise

namespace RitzMain.Geometry.Collar
open OrderedRefinement
noncomputable section

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Translation from centred coordinates to the original physical space. -/
def simplexAnnulusTranslation (b : AffineBasis ι ℝ E) : E ≃ᴬ[ℝ] E :=
  ContinuousAffineEquiv.constVAdd ℝ E (simplexHostCenter b)

@[simp] theorem simplexAnnulusTranslation_apply (b : AffineBasis ι ℝ E) (x : E) :
    simplexAnnulusTranslation b x = simplexHostCenter b + x := rfl

@[simp] theorem simplexAnnulusTranslation_symm_apply (b : AffineBasis ι ℝ E) (x : E) :
    (simplexAnnulusTranslation b).symm x = x - simplexHostCenter b := by
  change -simplexHostCenter b + x = x - simplexHostCenter b
  abel

theorem simplexAnnulusTranslation_image_convexHull (b : AffineBasis ι ℝ E) (S : Set E) :
    simplexAnnulusTranslation b '' convexHull ℝ S =
      convexHull ℝ (simplexAnnulusTranslation b '' S) :=
  (simplexAnnulusTranslation b).toAffineEquiv.toAffineMap.image_convexHull S

theorem simplexAnnulusTranslation_image_interior (b : AffineBasis ι ℝ E) (S : Set E) :
    simplexAnnulusTranslation b '' interior S = interior (simplexAnnulusTranslation b '' S) :=
  (simplexAnnulusTranslation b).toHomeomorph.image_interior S

/-- The actual finite set of original vertices after centring. -/
def simplexCenteredVertices (b : AffineBasis ι ℝ E) : Finset E := by
  classical
  exact Finset.univ.image (fun i => b i - simplexHostCenter b)

theorem coe_simplexCenteredVertices (b : AffineBasis ι ℝ E) :
    (simplexCenteredVertices b : Set E) = range (fun i => b i - simplexHostCenter b) := by
  classical
  ext x
  simp [simplexCenteredVertices]

theorem simplexAnnulusTranslation_image_centeredHull (b : AffineBasis ι ℝ E) :
    simplexAnnulusTranslation b '' convexHull ℝ (simplexCenteredVertices b : Set E) =
      convexHull ℝ (range b) := by
  have hrange : simplexAnnulusTranslation b '' range (fun i => b i - simplexHostCenter b) =
      range b := by
    ext x
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, by rw [simplexAnnulusTranslation_apply]; module⟩
    · rintro ⟨i, rfl⟩
      exact ⟨b i - simplexHostCenter b, mem_range_self i,
        by rw [simplexAnnulusTranslation_apply]; module⟩
  rw [simplexAnnulusTranslation_image_convexHull,
    coe_simplexCenteredVertices, hrange]

/-- Zero-interior is derived from the genuine original centroid, not supplied. -/
theorem zero_mem_interior_simplexCenteredHull (b : AffineBasis ι ℝ E) :
    (0 : E) ∈ interior (convexHull ℝ (simplexCenteredVertices b : Set E)) := by
  have hc : simplexHostCenter b ∈ simplexAnnulusTranslation b ''
      interior (convexHull ℝ (simplexCenteredVertices b : Set E)) := by
    rw [simplexAnnulusTranslation_image_interior, simplexAnnulusTranslation_image_centeredHull]
    exact simplexHostCenter_mem_interior b
  obtain ⟨x, hx, hxeq⟩ := hc
  have hx0 : x = 0 := by
    apply (simplexAnnulusTranslation b).injective
    simpa only [simplexAnnulusTranslation_apply, add_zero] using hxeq
  simpa only [hx0] using hx

/-- The inner scaled centred body becomes exactly the actual contracted host. -/
theorem simplexAnnulusTranslation_image_scaledCenteredHull (b : AffineBasis ι ℝ E)
    (t : ℝ) (ht : 0 < t) :
    simplexAnnulusTranslation b '' (t • convexHull ℝ (simplexCenteredVertices b : Set E)) =
      convexHull ℝ (range (simplexHostBasis b t ht)) := by
  rw [← convexHull_smul,
    simplexAnnulusTranslation_image_convexHull]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    rw [coe_simplexCenteredVertices] at hy
    obtain ⟨i, rfl⟩ := hy
    exact ⟨i, by rw [simplexHostBasis_apply, simplexAnnulusTranslation_apply]⟩
  · rintro ⟨i, rfl⟩
    refine ⟨t • (b i - simplexHostCenter b), ⟨b i - simplexHostCenter b, ?_, rfl⟩, ?_⟩
    · rw [coe_simplexCenteredVertices]
      exact mem_range_self i
    · rw [simplexAnnulusTranslation_apply, simplexHostBasis_apply]

theorem simplexAnnulusTranslation_image_annulus (b : AffineBasis ι ℝ E)
    (t : ℝ) (ht : 0 < t) :
    simplexAnnulusTranslation b ''
        homotheticAnnulus (convexHull ℝ (simplexCenteredVertices b : Set E)) t 1 =
      convexHull ℝ (range b) \ interior (convexHull ℝ (range (simplexHostBasis b t ht))) := by
  rw [homotheticAnnulus, one_smul,
    Set.image_sdiff (simplexAnnulusTranslation b).injective,
    simplexAnnulusTranslation_image_interior,
    simplexAnnulusTranslation_image_centeredHull,
    simplexAnnulusTranslation_image_scaledCenteredHull b t ht]

/-- The physical cells are literal translates of the constructed centred
supporting-face frusta; the family is defined before its cover theorem. -/
def simplexAnnulusCells (b : AffineBasis ι ℝ E) (t : ℝ) : Set (Set E) :=
  (fun W : Set E => simplexAnnulusTranslation b '' W) ''
    polytopeFrustumCells (simplexCenteredVertices b) t 1

theorem finite_simplexAnnulusCells (b : AffineBasis ι ℝ E) (t : ℝ) :
    (simplexAnnulusCells b t).Finite :=
  (finite_polytopeFrustumCells (simplexCenteredVertices b) t 1).image _

theorem simplexAnnulusCells_nonempty (b : AffineBasis ι ℝ E) {t : ℝ} (hlt : t ≤ 1)
    {W : Set E} (hW : W ∈ simplexAnnulusCells b t) : W.Nonempty := by
  obtain ⟨U, hU, rfl⟩ := hW
  obtain ⟨x, hx⟩ := polytopeFrustumCells_nonempty (simplexCenteredVertices b) hlt hU
  exact ⟨simplexAnnulusTranslation b x, x, hx, rfl⟩

theorem simplexAnnulusCells_isCompact (b : AffineBasis ι ℝ E) (t : ℝ)
    {W : Set E} (hW : W ∈ simplexAnnulusCells b t) : IsCompact W := by
  obtain ⟨U, hU, rfl⟩ := hW
  exact (polytopeFrustumCells_isCompact (simplexCenteredVertices b) t 1 hU).image
    (simplexAnnulusTranslation b).continuous_toFun

theorem simplexAnnulusCells_convex (b : AffineBasis ι ℝ E) {t : ℝ} (ht : 0 < t)
    {W : Set E} (hW : W ∈ simplexAnnulusCells b t) : Convex ℝ W := by
  obtain ⟨U, hU, rfl⟩ := hW
  exact Convex.affine_image (simplexAnnulusTranslation b).toAffineEquiv.toAffineMap
    (polytopeFrustumCells_convex (simplexCenteredVertices b) ht hU)

/-- Every physical cell is the convex hull of actual finitely many physical
vertices, transported from the constructed scaled supporting-face vertices. -/
theorem simplexAnnulusCells_finite_vertex_hull (b : AffineBasis ι ℝ E) {t : ℝ}
    (ht : 0 < t) (hlt : t ≤ 1) {W : Set E} (hW : W ∈ simplexAnnulusCells b t) :
    ∃ U : Finset E, convexHull ℝ (U : Set E) = W := by
  classical
  obtain ⟨Z, hZ, rfl⟩ := hW
  obtain ⟨U, hU⟩ := polytopeFrustumCells_finite_vertex_hull (simplexCenteredVertices b) ht hlt hZ
  refine ⟨U.image (simplexAnnulusTranslation b), ?_⟩
  rw [Finset.coe_image,
    ← simplexAnnulusTranslation_image_convexHull, hU]

/-- Exact physical coverage includes both original and contracted boundaries. -/
theorem sUnion_simplexAnnulusCells (b : AffineBasis ι ℝ E) (t : ℝ) (ht : 0 < t) :
    ⋃₀ simplexAnnulusCells b t =
      convexHull ℝ (range b) \ interior (convexHull ℝ (range (simplexHostBasis b t ht))) := by
  rw [simplexAnnulusCells, ← Set.image_sUnion,
    sUnion_polytopeFrustumCells (simplexCenteredVertices b)
      (zero_mem_interior_simplexCenteredHull b) ht zero_lt_one,
    simplexAnnulusTranslation_image_annulus b t ht]

/-- A genuine full simplex supplies the actual finite physical polytopal
cover of the annulus around its centroid-contracted host. -/
theorem exists_finite_simplex_annulus_cover (b : AffineBasis ι ℝ E)
    (t : ℝ) (ht : 0 < t) (hlt : t < 1) :
    ∃ F : Set (Set E), F.Finite ∧
      (∀ W ∈ F, W.Nonempty ∧ IsCompact W ∧ Convex ℝ W ∧
        ∃ U : Finset E, convexHull ℝ (U : Set E) = W) ∧
      ⋃₀ F = convexHull ℝ (range b) \ interior (convexHull ℝ (range (simplexHostBasis b t ht))) ∧
      F = simplexAnnulusCells b t := by
  exact ⟨simplexAnnulusCells b t, finite_simplexAnnulusCells b t,
    fun W hW => ⟨simplexAnnulusCells_nonempty b hlt.le hW,
      simplexAnnulusCells_isCompact b t hW, simplexAnnulusCells_convex b ht hW,
      simplexAnnulusCells_finite_vertex_hull b ht hlt.le hW⟩,
    sUnion_simplexAnnulusCells b t ht, rfl⟩

/-- Translation preserves an actual exposing linear functional: its values
gain one common constant, which cancels in every comparison. -/
theorem isExposed_simplexAnnulusTranslation (b : AffineBasis ι ℝ E) {A B : Set E}
    (hB : IsExposed ℝ A B) :
    IsExposed ℝ (simplexAnnulusTranslation b '' A) (simplexAnnulusTranslation b '' B) := by
  intro hne
  obtain ⟨_z, x, hx, _hxz⟩ := hne
  obtain ⟨l, hl⟩ := hB ⟨x, hx⟩
  have hvalue (y : E) : l (simplexAnnulusTranslation b y) = l (simplexHostCenter b) + l y := by
    rw [simplexAnnulusTranslation_apply, map_add]
  refine ⟨l, ?_⟩
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [hl] at hx
    refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    rw [hvalue y, hvalue x]
    exact add_le_add le_rfl (hx.2 y hy)
  · rintro ⟨⟨x, hx, rfl⟩, hmax⟩
    refine ⟨x, ?_, rfl⟩
    rw [hl]
    refine ⟨hx, ?_⟩
    intro y hy
    have h := hmax (simplexAnnulusTranslation b y) ⟨y, hy, rfl⟩
    rw [hvalue y, hvalue x] at h
    linarith

/-- Literal physical cell intersections are exposed in both incident cells. -/
theorem simplexAnnulusCells_inter_isExposed (b : AffineBasis ι ℝ E) {t : ℝ} (ht : 0 < t)
    {U W : Set E} (hU : U ∈ simplexAnnulusCells b t) (hW : W ∈ simplexAnnulusCells b t) :
    IsExposed ℝ U (U ∩ W) ∧ IsExposed ℝ W (U ∩ W) := by
  obtain ⟨A, hA, rfl⟩ := hU
  obtain ⟨B, hB, rfl⟩ := hW
  obtain ⟨hAB, hBA⟩ := polytopeFrustumCells_inter_isExposed (simplexCenteredVertices b)
    (zero_mem_interior_simplexCenteredHull b) ht hA hB
  constructor
  · have h := isExposed_simplexAnnulusTranslation b hAB
    rw [Set.image_inter (simplexAnnulusTranslation b).injective] at h
    exact h
  · have h := isExposed_simplexAnnulusTranslation b hBA
    rw [Set.image_inter (simplexAnnulusTranslation b).injective] at h
    exact h

theorem exists_finite_face_to_face_simplex_annulus_cover (b : AffineBasis ι ℝ E)
    (t : ℝ) (ht : 0 < t) (hlt : t < 1) :
    ∃ F : Set (Set E), F.Finite ∧
      (∀ W ∈ F, W.Nonempty ∧ IsCompact W ∧ Convex ℝ W ∧
        ∃ U : Finset E, convexHull ℝ (U : Set E) = W) ∧
      ⋃₀ F = convexHull ℝ (range b) \ interior (convexHull ℝ (range (simplexHostBasis b t ht))) ∧
      (∀ U ∈ F, ∀ W ∈ F, IsExposed ℝ U (U ∩ W) ∧ IsExposed ℝ W (U ∩ W)) ∧
      F = simplexAnnulusCells b t := by
  exact ⟨simplexAnnulusCells b t, finite_simplexAnnulusCells b t,
    fun W hW => ⟨simplexAnnulusCells_nonempty b hlt.le hW,
      simplexAnnulusCells_isCompact b t hW, simplexAnnulusCells_convex b ht hW,
      simplexAnnulusCells_finite_vertex_hull b ht hlt.le hW⟩,
    sUnion_simplexAnnulusCells b t ht,
    fun U hU W hW => simplexAnnulusCells_inter_isExposed b ht hU hW, rfl⟩

end
end RitzMain.Geometry.Collar
