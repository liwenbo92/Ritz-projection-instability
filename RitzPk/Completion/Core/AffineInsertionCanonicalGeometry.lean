import RitzPk.Completion.Core.AffineInsertionFamily
import RitzPk.Completion.Core.CanonicalInputs
import RitzMain.Geometry.CoreBoundaryTrace

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion
open RitzMain.Geometry.OrderedRefinement (simplexHostCenter)
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open RitzMain.Geometry RitzMain.Geometry.Collar Set Metric
open scoped Classical

variable {n k : ℕ}

namespace EnclosedSeed
variable (S : EnclosedSeed (n+1) k) (hk : 0 < k) (I : S.CanonicalInputs hk)

def centeredCanonicalComplex (center : E (n+1)) (J : ℕ) :
    _root_.Geometry.SimplicialComplex ℝ (E (n+1)) :=
  physicalPlacedStageComplex (I.input J).mesh.complex (-center) 1 (by norm_num)

/-- Geometric properties which are constructed below, rather than
accepted as new input fields of CanonicalInputs or AffineSupplyData. -/
structure CanonicalInsertionGeometry where
  center : E (n+1)
  center_in_outer : center ∈ (S.geometry.outer : Set (E (n+1)))
  vertices : Finset (E (n+1))
  body : convexHull ℝ (vertices : Set (E (n+1))) =
    physicalSectionScale (-center) 1 '' closure (S.geometry.outer : Set (E (n+1)))
  originInterior : (0 : E (n+1)) ∈ interior (convexHull ℝ (vertices : Set (E (n+1))))
  boundary : _root_.Geometry.SimplicialComplex ℝ (E (n+1))
  boundarySpace : boundary.space = frontier (convexHull ℝ (vertices : Set (E (n+1))))
  boundaryFinite : boundary.faces.Finite
  boundarySupporting : ∀ s ∈ boundary.faces,
    ∃ G ∈ properSupportingFaces (convexHull ℝ (vertices : Set (E (n+1)))),
      (s : Set (E (n+1))) ⊆ G
  commonBoundary : ∀ J, boundary ≤ S.centeredCanonicalComplex hk I center J
  upper : ℝ
  upper_pos : 0 < upper
  diameter : ∀ J s, s ∈ (S.centeredCanonicalComplex hk I center J).faces →
    s.card = (n+1)+1 →
    I.minimum * I.ratio^(2*(I.intercept+I.slope*J)) ≤
      Metric.diam (convexHull ℝ (s : Set (E (n+1)))) ∧
      Metric.diam (convexHull ℝ (s : Set (E (n+1)))) ≤ upper
  shape : ∀ J, fullFacePhysicalShapeBound (n+1)
    (S.centeredCanonicalComplex hk I center J) I.shape

/-- All centered canonical carrier and boundary inputs for the preserved
uniform host theorem are constructed from the original seed and I. -/
theorem canonicalInsertionGeometry_exists : Nonempty (S.CanonicalInsertionGeometry hk I) := by
  obtain ⟨center, hcParent⟩ := S.geometry.parentNonempty
  have hc : center ∈ (S.geometry.outer : Set (E (n+1))) :=
    S.geometry.parentCompactInOuter (subset_closure hcParent)
  let V₀ : Finset (E (n+1)) := Finset.univ.image S.outerVertices
  let V := V₀.image (physicalSectionScaleAffine (-center) 1)
  let A := physicalSectionScaleAffine (-center) (1 : ℝ)
  have hA : Function.Injective A := physicalSectionScale_injective (-center) (by norm_num)
  have hV₀ : (V₀ : Set (E (n+1))) = range S.outerVertices := by
    simp only [V₀, Finset.coe_image, Finset.coe_univ, image_univ]
  have hbody : convexHull ℝ (V : Set (E (n+1))) =
      physicalSectionScale (-center) 1 '' closure (S.geometry.outer : Set (E (n+1))) := by
    unfold V; rw [Finset.coe_image, ← AffineMap.image_convexHull, hV₀, ← S.outerHull] <;> rfl
  have h0 : (0 : E (n+1)) ∈ interior (convexHull ℝ (V : Set (E (n+1)))) := by
    rw [hbody, ← physicalSectionScale_image_interior (-center) 1 (by norm_num)]
    refine ⟨center, ?_, ?_⟩
    · rw [← S.outerActual]
      exact hc
    · simp [physicalSectionScale]
  have hspace (J : ℕ) : (S.centeredCanonicalComplex hk I center J).space =
      convexHull ℝ (V : Set (E (n+1))) := by
    rw [centeredCanonicalComplex, physicalPlacedStageComplex_space,
      (I.input J).mesh.carrier_eq, hbody]
  have hfinite (J : ℕ) : (S.centeredCanonicalComplex hk I center J).faces.Finite :=
    simplicialComplexAffineImage_finite_faces (I.input J).mesh.complex A hA (I.input J).mesh.finite_faces
  let B := coreBoundaryTrace V (S.centeredCanonicalComplex hk I center 0)
  have hBspace : B.space = frontier (convexHull ℝ (V : Set (E (n+1)))) :=
    coreBoundaryTrace_space V h0 _ (hspace 0)
  have hBfinite : B.faces.Finite := coreBoundaryTrace_finite_faces V _ (hfinite 0)
  have hBsub : boundaryFacesSubordinate (convexHull ℝ (V : Set (E (n+1)))) B :=
    coreBoundaryTrace_faces_subordinate V _
  have hfrontier : frontier (closure (S.geometry.outer : Set (E (n+1)))) =
      frontier (S.geometry.outer : Set (E (n+1))) := by
    rw [frontier, frontier, isClosed_closure.closure_eq,
      S.geometry.outer.isOpen.interior_eq, ← S.outerActual]
  have hcommon (J : ℕ) : B ≤ S.centeredCanonicalComplex hk I center J := by
    intro f hf
    have hf0 : f ∈ (S.centeredCanonicalComplex hk I center 0).faces :=
      (coreBoundaryTrace_le V _ hf)
    have hfB : convexHull ℝ (f : Set (E (n+1))) ⊆
        frontier (convexHull ℝ (V : Set (E (n+1)))) :=
      coreBoundaryTrace_face_hull_subset_frontier V _ hf
    change f ∈ (simplicialComplexAffineImage (I.input 0).mesh.complex A hA).faces at hf0
    obtain ⟨s, hs, he⟩ :=
      (simplicialComplexAffineImage_mem_faces (I.input 0).mesh.complex A hA f).mp hf0
    have hsB : convexHull ℝ (s : Set (E (n+1))) ⊆
        frontier (S.geometry.outer : Set (E (n+1))) := by
      intro x hx
      have hxF : A x ∈ convexHull ℝ (f : Set (E (n+1))) := by
        rw [he, convexHull_finset_affineImage]
        exact mem_image_of_mem A hx
      have hxb := hfB hxF
      rw [hbody, ← physicalSectionScale_image_frontier (-center) 1 (by norm_num),
        hfrontier] at hxb
      obtain ⟨y, hy, hyx⟩ := hxb
      exact hA hyx ▸ hy
    have htrace : traceFaceSets (I.input 0).mesh
        (frontier (S.geometry.outer : Set (E (n+1)))) =
        traceFaceSets (I.input J).mesh
          (frontier (S.geometry.outer : Set (E (n+1)))) := by
      rw [I.actualMesh 0, I.actualMesh J]
      exact S.geometry.completedMesh_boundary_eq _ _
    have hrestriction := hullRestricted_eq_of_traceFaceSets (I.input 0).mesh
      (I.input J).mesh (frontier (S.geometry.outer : Set (E (n+1)))) htrace
    have hsJ : s ∈ (I.input J).mesh.complex.faces := by
      have hm : s ∈ (hullRestrictedComplex (I.input 0).mesh.complex
        (frontier (S.geometry.outer : Set (E (n+1))))).faces := ⟨hs, hsB⟩
      rw [hrestriction] at hm
      exact hm.1
    change f ∈ (simplicialComplexAffineImage (I.input J).mesh.complex A hA).faces
    rw [he]
    exact simplicialComplexAffineImage_image_face _ _ _ hsJ
  let upper := max 1 (Metric.diam (closure (S.geometry.outer : Set (E (n+1)))))
  have hu : 0 < upper := (by norm_num : (0 : ℝ) < 1).trans_le (le_max_left _ _)
  have hraw (J : ℕ) (s : Finset (E (n+1)))
      (hs : s ∈ (I.input J).mesh.complex.faces) (hcard : s.card = (n+1)+1) :
      I.minimum * I.ratio^(2*(I.intercept+I.slope*J)) ≤
        Metric.diam (convexHull ℝ (s : Set (E (n+1)))) ∧
        Metric.diam (convexHull ℝ (s : Set (E (n+1)))) ≤ upper := by
    have hsBody : convexHull ℝ (s : Set (E (n+1))) ⊆
        closure (S.geometry.outer : Set (E (n+1))) := by
      rw [← (I.input J).mesh.carrier_eq]
      exact _root_.Geometry.SimplicialComplex.convexHull_subset_space hs
    exact ⟨(I.input J).minBound.trans
      (((I.input J).mesh.minDiameter_isLeast ⟨center, hc⟩).2
        ⟨⟨s, hs, hcard⟩, rfl⟩),
      (Metric.diam_mono hsBody (I.input J).bounded.closure).trans (le_max_right _ _)⟩
  have hscaled (J : ℕ) := physicalPlacedStageComplex_scaled_fullFace_bounds
    (I.input J).mesh.complex (-center) 1 (by norm_num) (hraw J)
      (fun s hs hcard => (I.input J).shape ⟨s, hs, hcard⟩)
  exact ⟨{
    center := center, center_in_outer := hc, vertices := V, body := hbody
    originInterior := h0, boundary := B, boundarySpace := hBspace
    boundaryFinite := hBfinite, boundarySupporting := hBsub
    commonBoundary := hcommon, upper := upper, upper_pos := hu
    diameter := fun J => by simpa only [one_mul] using! (hscaled J).1
    shape := fun J => (hscaled J).2 }⟩

/-- The actual canonical meshes now instantiate the uniform global mesh
producer with no new geometric input. The source/dual certificate and
scalar-envelope assembly are deliberately absent from this conclusion. -/
theorem canonicalCore_uniform_insertions
    (Ω : TopologicalSpace.Opens (E (n+1))) (M₀ : BoundaryFittedMesh Ω)
    (H : AffineHierarchy Ω M₀) (hne : (Ω : Set (E (n+1))).Nonempty) :
    ∃ (center x : E (n+1)) (R : ℝ) (start : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
      (a b κ : ℝ),
      center ∈ (S.geometry.outer : Set (E (n+1))) ∧
      0 < R ∧ IsCompact (closedBall x R) ∧ closedBall x R ⊆ (Ω : Set (E (n+1))) ∧
      0 < a ∧ a ≤ 1 ∧ 0 < b ∧ 0 < κ ∧
      ∀ m, start ≤ m → ∃ host : simplicialTopCells (H.mesh m).complex,
        simplicialTopCellHull (H.mesh m).complex host ⊆ ball x R ∧
        ∀ J, ∃ N : BoundaryFittedMesh Ω,
          let c := simplexHostCenter (physicalTopCellBasis (H.mesh m).complex host)
          let l := dyadic m * ρ
          let hl := mul_pos (dyadic_pos m) hρ
          physicalPlacedStageComplex (S.centeredCanonicalComplex hk I center J) c l hl ≤
            N.complex ∧
          physicalSectionScale c l '' (physicalSectionScale (-center) 1 ''
            closure (S.geometry.outer : Set (E (n+1)))) ⊆ closedBall x R ∧
          N.ShapeBound κ ∧ N.minDiameter ≤ N.maxDiameter ∧
          a*dyadic m*I.ratio^(2*(I.intercept+I.slope*J)) ≤ N.minDiameter ∧
          N.maxDiameter ≤ b*dyadic m := by
  obtain ⟨C⟩ := S.canonicalInsertionGeometry_exists hk I
  have hspace (J : ℕ) : (S.centeredCanonicalComplex hk I C.center J).space =
      convexHull ℝ (C.vertices : Set (E (n+1))) := by
    rw [centeredCanonicalComplex, physicalPlacedStageComplex_space,
      (I.input J).mesh.carrier_eq, C.body]
  have hfinite (J : ℕ) : (S.centeredCanonicalComplex hk I C.center J).faces.Finite :=
    simplicialComplexAffineImage_finite_faces (I.input J).mesh.complex (physicalSectionScaleAffine (-C.center) 1) (physicalSectionScale_injective _ (by norm_num)) (I.input J).mesh.finite_faces
  obtain ⟨x, R, start, ρ, hρ, a, b, κ, hR, hK, hKΩ, ha, ha1, hb, hκ, hfamily⟩ :=
    affineHierarchy_insert_fixed_boundary_family M₀ H hne C.vertices C.originInterior
      C.boundary C.boundarySpace C.boundaryFinite C.boundarySupporting
      (S.centeredCanonicalComplex hk I C.center) hspace hfinite C.commonBoundary
      (fun J => I.ratio^(2*(I.intercept+I.slope*J)))
      (fun J => ⟨(I.input J).hPos, (I.input J).hLeOne⟩)
      I.minimum C.upper I.shape I.minimum_pos C.upper_pos C.diameter C.shape
  refine ⟨C.center, x, R, start, ρ, hρ, a, b, κ, C.center_in_outer,
    hR, hK, hKΩ, ha, ha1, hb, hκ, ?_⟩
  intro m hm
  obtain ⟨host, hhost, hmesh⟩ := hfamily m hm
  refine ⟨host, hhost, ?_⟩
  intro J
  obtain ⟨N, hretain, hsupport, hshape, hminmax, hmin, hmax⟩ := hmesh J
  rw [C.body] at hsupport
  exact ⟨N, hretain, hsupport, hshape, hminmax, hmin, hmax⟩

end EnclosedSeed
end RitzPk.Completion
