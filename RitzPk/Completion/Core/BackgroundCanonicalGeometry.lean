import RitzPk.Completion.Core.BackgroundInsertionFamily
import RitzPk.Completion.Core.AffineInsertionCanonicalGeometry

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

theorem canonicalCore_background_insertions
    (Ω : TopologicalSpace.Opens (E (n+1))) (G : AdmissibleRitzBackground Ω)
    (hΩ : Bornology.IsBounded (Ω : Set (E (n+1))))
    (hne : (Ω : Set (E (n+1))).Nonempty) :
    ∃ (center x : E (n+1)) (R : ℝ) (start : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
      (a b κ : ℝ),
      center ∈ (S.geometry.outer : Set (E (n+1))) ∧
      0 < R ∧ IsCompact (closedBall x R) ∧ closedBall x R ⊆ (Ω : Set (E (n+1))) ∧
      0 < a ∧ a ≤ 1 ∧ 0 < b ∧ 0 < κ ∧
      ∀ m, start ≤ m →
        closedBall x R ⊆ (backgroundDomain G m : Set (E (n+1))) ∧
        ∃ host : simplicialTopCells (backgroundMesh G m).complex,
          simplicialTopCellHull (backgroundMesh G m).complex host ⊆ ball x R ∧
          ∀ J, ∃ N : BoundaryFittedMesh (backgroundDomain G m),
            let c := simplexHostCenter (physicalTopCellBasis (backgroundMesh G m).complex host)
            let l := dyadic m * ρ
            let hl := mul_pos (dyadic_pos m) hρ
            physicalPlacedStageComplex (S.centeredCanonicalComplex hk I center J) c l hl ≤
              N.complex ∧
            physicalSectionScale c l '' (physicalSectionScale (-center) 1 ''
              closure (S.geometry.outer : Set (E (n+1)))) ⊆ closedBall x R ∧
            N.ShapeBound κ ∧ N.minDiameter ≤ N.maxDiameter ∧
            a*dyadic m*I.ratio^(2*(I.intercept+I.slope*J)) ≤ N.minDiameter ∧
            N.maxDiameter ≤ b*dyadic m ∧
            topCellBoundaryContactFaces (n+1) (backgroundDomain G m : Set (E (n+1)))
              N.complex =
            topCellBoundaryContactFaces (n+1) (backgroundDomain G m : Set (E (n+1)))
              (backgroundMesh G m).complex := by
  obtain ⟨C⟩ := S.canonicalInsertionGeometry_exists hk I
  have hspace (J : ℕ) : (S.centeredCanonicalComplex hk I C.center J).space =
      convexHull ℝ (C.vertices : Set (E (n+1))) := by
    rw [centeredCanonicalComplex, physicalPlacedStageComplex_space,
      (I.input J).mesh.carrier_eq, C.body]
  have hfinite (J : ℕ) : (S.centeredCanonicalComplex hk I C.center J).faces.Finite :=
    simplicialComplexAffineImage_finite_faces (I.input J).mesh.complex (physicalSectionScaleAffine (-C.center) 1) (physicalSectionScale_injective _ (by norm_num)) (I.input J).mesh.finite_faces
  obtain ⟨x, R, start, ρ, hρ, a, b, κ, hR, hK, hKΩ, ha, ha1, hb, hκ, hfamily⟩ :=
    background_insert_fixed_boundary_family G hΩ hne C.vertices C.originInterior
      C.boundary C.boundarySpace C.boundaryFinite C.boundarySupporting
      (S.centeredCanonicalComplex hk I C.center) hspace hfinite C.commonBoundary
      (fun J => I.ratio^(2*(I.intercept+I.slope*J)))
      (fun J => ⟨(I.input J).hPos, (I.input J).hLeOne⟩)
      I.minimum C.upper I.shape I.minimum_pos C.upper_pos C.diameter C.shape
  refine ⟨C.center, x, R, start, ρ, hρ, a, b, κ, C.center_in_outer,
    hR, hK, hKΩ, ha, ha1, hb, hκ, ?_⟩
  intro m hm
  obtain ⟨hKD, host, hhost, hmesh⟩ := hfamily m hm
  refine ⟨hKD, host, hhost, ?_⟩
  intro J
  obtain ⟨N, hretain, hsupport, hshape, hminmax, hmin, hmax, hcontact⟩ := hmesh J
  rw [C.body] at hsupport
  exact ⟨N, hretain, hsupport, hshape, hminmax, hmin, hmax, hcontact⟩

end EnclosedSeed
end RitzPk.Completion
