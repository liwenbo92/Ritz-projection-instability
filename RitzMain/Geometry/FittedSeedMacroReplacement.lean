import RitzMain.Geometry.FittedSeedCollar
import RitzMain.Geometry.CenteredSimplexBoundary
import RitzMain.Geometry.MacroSeedRetention
import RitzMain.Geometry.SimplexFillingPurity

/-!
Actual insertion of a scalar-similar seed into an original macro simplex.
The positive scale is fixed before every later seed complex and boundary
triangulation. Double-buffer construction, exact local filling, translation
to the original coordinates and replacement in the original complex are all
performed. The entire induced seed complex and all other original faces are
retained. This geometric endpoint asserts no FEM energy or Ritz instability.
-/

set_option autoImplicit false
open Set
open scoped Pointwise

namespace RitzMain.Geometry.Collar
open RitzMain.Geometry.OrderedRefinement
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}

/-- Only a positive scalar similarity and the original centroid translation
are used for the physical seed in the final construction. -/
def similaritySeedInMacro (D : _root_.Geometry.SimplicialComplex ℝ E)
    (b : AffineBasis (Fin (d + 1)) ℝ E) (ρ : ℝ) (hρ : ρ ≠ 0) :
    _root_.Geometry.SimplicialComplex ℝ E :=
  simplicialComplexAffineImage (scalarBoundaryComplex D ρ hρ)
    (simplexAnnulusTranslation b).toAffineEquiv.toAffineMap (simplexAnnulusTranslation b).injective

theorem similaritySeedInMacro_space (D : _root_.Geometry.SimplicialComplex ℝ E)
    (b : AffineBasis (Fin (d + 1)) ℝ E) (ρ : ℝ) (hρ : ρ ≠ 0) :
    (similaritySeedInMacro D b ρ hρ).space = simplexAnnulusTranslation b '' (ρ • D.space) := by
  rw [similaritySeedInMacro, simplicialComplexAffineImage_space, scalarBoundaryComplex_space]
  rfl

theorem similaritySeedInMacro_vertices (D : _root_.Geometry.SimplicialComplex ℝ E)
    (b : AffineBasis (Fin (d + 1)) ℝ E) (ρ : ℝ) (hρ : ρ ≠ 0) :
    (similaritySeedInMacro D b ρ hρ).vertices = simplexAnnulusTranslation b '' (ρ • D.vertices) := by
  rw [similaritySeedInMacro, simplicialComplexAffineImage_vertices, scalarBoundaryComplex_vertices]
  rfl

theorem similaritySeedInMacro_point_dist (b : AffineBasis (Fin (d + 1)) ℝ E)
    (ρ : ℝ) (hρ : 0 < ρ) (x y : E) :
    dist (simplexAnnulusTranslation b (ρ • x)) (simplexAnnulusTranslation b (ρ • y)) =
      ρ * dist x y := by
  simp only [simplexAnnulusTranslation_apply, dist_add_left]
  exact positive_scalar_dist ρ hρ x y

/-- The original coarse complex and macro determine one geometric scale,
before any later actual core mesh. For every admissible finite seed complex
the construction produces a finite replacement on the very same space.
The physical closed seed restriction is exactly its scalar-similar original
complex, with no extra vertices or subdivisions. -/
theorem exists_uniform_fitted_seed_macro_replacement
    (K : _root_.Geometry.SimplicialComplex ℝ E)
    (b : AffineBasis (Fin (d + 1)) ℝ E)
    (hmacro : basisCellVertices b ∈ K.faces) (hKfinite : K.faces.Finite)
    (Vp : Finset E) (h0p : (0 : E) ∈ interior (convexHull ℝ (Vp : Set E))) :
    ∃ (ρ : ℝ) (hρ : 0 < ρ),
      ((2 : ℝ) • convexHull ℝ (scaledPolytopeVertices ρ Vp : Set E) ⊆
        interior ((1 / 2 : ℝ) • convexHull ℝ (simplexCenteredVertices b : Set E))) ∧
      ∀ (D Kp : _root_.Geometry.SimplicialComplex ℝ E),
        D.space = convexHull ℝ (Vp : Set E) → D.faces.Finite →
        restrictComplex D (frontier (convexHull ℝ (Vp : Set E))) = Kp →
        Kp.space = frontier (convexHull ℝ (Vp : Set E)) → Kp.faces.Finite →
        (∀ s ∈ Kp.faces, ∃ G ∈ properSupportingFaces (convexHull ℝ (Vp : Set E)),
          (s : Set E) ⊆ G) →
        ∃ L : _root_.Geometry.SimplicialComplex ℝ E,
          L.space = K.space ∧ L.faces.Finite ∧ similaritySeedInMacro D b ρ hρ.ne' ≤ L ∧
          restrictComplex L (simplexAnnulusTranslation b ''
            convexHull ℝ (scaledPolytopeVertices ρ Vp : Set E)) =
              similaritySeedInMacro D b ρ hρ.ne' ∧
          (∀ t ∈ K.faces, t ≠ basisCellVertices b → t ∈ L.faces) ∧
          (∀ t ∈ L.faces, t ∉ K.faces → convexHull ℝ (t : Set E) ⊆ convexHull ℝ (range b)) ∧
          (∀ H : Set E, Disjoint H (convexHull ℝ (range b)) →
            restrictComplex L H = restrictComplex K H) := by
  letI : FiniteDimensional ℝ E := b.finiteDimensional
  let Vq := simplexCenteredVertices b
  let Q := convexHull ℝ (Vq : Set E)
  let Kq := simplexBoundaryComplex (centeredMacroBasis b)
  have h0q : (0 : E) ∈ interior Q := zero_mem_interior_simplexCenteredHull b
  have hKqspace : Kq.space = frontier Q := by
    rw [simplexBoundaryComplex_space, centeredMacroBasis_hull]
  have hKqfinite : Kq.faces.Finite := simplexBoundaryComplex_finite_faces _
  have hsubq : ∀ s ∈ Kq.faces, ∃ G ∈ properSupportingFaces Q, (s : Set E) ⊆ G := by
    intro s hs
    simpa only [centeredMacroBasis_hull] using
      (simplexBoundaryComplex_faces_subordinate (centeredMacroBasis b) hs)
  obtain ⟨ρ, hρ, hfit, hfill⟩ := exists_uniform_fitted_seed_filling Vp Vq h0p h0q
  refine ⟨ρ, hρ, hfit, ?_⟩
  intro D Kp hDspace hDfinite hDboundary hKpspace hKpfinite hsubp
  obtain ⟨R, hRspace, hRfinite, _hDR, hRcore, hRboundary⟩ :=
    hfill D Kp Kq hDspace hDfinite hDboundary hKpspace hKqspace hKpfinite hKqfinite hsubp hsubq
  let T := simplexAnnulusTranslation b
  let S := convexHull ℝ (range b)
  let Pρ := convexHull ℝ (scaledPolytopeVertices ρ Vp : Set E)
  let Rphys := simplicialComplexAffineImage R T.toAffineEquiv.toAffineMap T.injective
  have hTQ : T '' Q = S := simplexAnnulusTranslation_image_centeredHull b
  have hTfront : T '' frontier Q = frontier S := by
    calc
      _ = frontier (T '' Q) := T.toHomeomorph.image_frontier Q
      _ = frontier S := congrArg frontier hTQ
  have hRphysSpace : Rphys.space = S := by
    rw [simplicialComplexAffineImage_space, hRspace]
    exact hTQ
  have hRphysBoundary : restrictComplex Rphys (frontier S) = simplexBoundaryComplex b := by
    calc
      _ = restrictComplex Rphys (T '' frontier Q) := by rw [hTfront]
      _ = simplicialComplexAffineImage (restrictComplex R (frontier Q))
          T.toAffineEquiv.toAffineMap T.injective :=
        simplicialComplexAffineImage_restrict_image R _ _ _
      _ = simplicialComplexAffineImage Kq T.toAffineEquiv.toAffineMap T.injective := by rw [hRboundary]
      _ = simplexBoundaryComplex b := centeredMacroBoundary_image b
  have hRphysFinite : Rphys.faces.Finite := simplicialComplexAffineImage_finite_faces R _ _ hRfinite
  let L := replaceMacroComplex K b hmacro Rphys hRphysSpace hRphysBoundary
  have hCoreFit : Pρ ⊆ interior Q := by
    have h0ρ : (0 : E) ∈ interior Pρ :=
      zero_mem_interior_scaledPolytopeHull Vp h0p ρ hρ.ne'
    intro x hx
    apply half_smul_subset_interior (convex_convexHull ℝ (Vq : Set E)) h0q
    exact interior_subset (hfit
      (self_subset_two_smul (convex_convexHull ℝ _) (interior_subset h0ρ) hx))
  have hPhysicalCoreFit : T '' Pρ ⊆ interior S := by
    have hTint : T '' interior Q = interior S :=
      (simplexAnnulusTranslation_image_interior b Q).trans (congrArg interior hTQ)
    rw [← hTint]
    exact Set.image_mono hCoreFit
  have hRphysCore : restrictComplex Rphys (T '' Pρ) = similaritySeedInMacro D b ρ hρ.ne' := by
    calc
      _ = simplicialComplexAffineImage (restrictComplex R Pρ)
          T.toAffineEquiv.toAffineMap T.injective :=
        simplicialComplexAffineImage_restrict_image R _ _ Pρ
      _ = similaritySeedInMacro D b ρ hρ.ne' := by rw [hRcore]; rfl
  have hLcore : restrictComplex L (T '' Pρ) = similaritySeedInMacro D b ρ hρ.ne' := by
    rw [replaceMacroComplex_restrict_interior_region K b hmacro Rphys
      hRphysSpace hRphysBoundary hPhysicalCoreFit, hRphysCore]
  refine ⟨L, replaceMacroComplex_space K b hmacro Rphys hRphysSpace hRphysBoundary,
    replaceMacroComplex_finite_faces K b hmacro Rphys hRphysSpace hRphysBoundary hKfinite hRphysFinite,
    le_of_restrictComplex_eq L _ _ hLcore, hLcore, ?_, ?_, ?_⟩
  · exact fun _ ht hneq => replaceMacroComplex_old_face_mem K b hmacro Rphys
      hRphysSpace hRphysBoundary ht hneq
  · exact fun _ ht htnot => replaceMacroComplex_new_face_hull_subset K b hmacro Rphys
      hRphysSpace hRphysBoundary ht htnot
  · exact fun _ hH => replaceMacroComplex_restrict_disjoint K b hmacro Rphys
      hRphysSpace hRphysBoundary hH

end
end RitzMain.Geometry.Collar
