import RitzPk.Completion.Geometry.ExactClearanceHosts
import RitzPk.Completion.Core.BackgroundInsertionGeometry
import RitzPk.Completion.Core.AffineInsertionCanonicalGeometry

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion
open RitzMain.Geometry.OrderedRefinement (simplexHostCenter)
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open RitzMain.Geometry RitzMain.Geometry.Collar Set Metric
open RitzPk.Completion.Geometry
open scoped Classical

/-- Reusable for an arbitrary filling. Even a long collar edge is
contained in the old cell. No relation to a nominal size is needed. -/
theorem affineFilling_face_diameter_le {d : ℕ}
    (M : _root_.Geometry.SimplicialComplex ℝ (E d))
    (host : simplicialTopCells M)
    (F : _root_.Geometry.SimplicialComplex ℝ (E d))
    (hspace : F.space = simplicialTopCellHull M host)
    {s : Finset (E d)} (hs : s ∈ F.faces) :
    Metric.diam (convexHull ℝ (s : Set (E d))) ≤
      Metric.diam (simplicialTopCellHull M host) :=
  Metric.diam_mono ((F.convexHull_subset_space hs).trans hspace.subset)
    (simplicialTopCellHull_isBounded M host)

namespace EnclosedSeed
variable {n k : ℕ} (S : EnclosedSeed (n+1) k) (hk : 0 < k) (I : S.CanonicalInputs hk)

/-- Choose the reservoir, scale factor and all geometric constants before
the exterior level and the generation. The minimum accounts for both
the old cells and the newly inserted canonical mesh. -/
theorem canonicalCore_moving_insertions
    (Ω : TopologicalSpace.Opens (E (n+1))) (Q : MovingGrid Ω) :
    ∃ (center x : E (n+1)) (R : ℝ) (start : ℕ) (ρ : ℝ) (hρ : 0 < ρ) (a κ : ℝ),
      center ∈ (S.geometry.outer : Set (E (n+1))) ∧
      0 < R ∧ IsCompact (closedBall x R) ∧ closedBall x R ⊆ (Ω : Set (E (n+1))) ∧
      0 < a ∧ a ≤ 1 ∧ 0 < κ ∧
      ∀ m, start ≤ m →
        closedBall x R ⊆ (Q.domain m : Set (E (n+1))) ∧
        ∃ host : simplicialTopCells (Q.mesh m).complex,
          ∀ J, ∃ N : BoundaryFittedMesh (Q.domain m),
            let c := simplexHostCenter (physicalTopCellBasis (Q.mesh m).complex host)
            let l := Q.scale m * ρ
            let hl := mul_pos (Q.scale_pos m) hρ
            physicalPlacedStageComplex (S.centeredCanonicalComplex hk I center J) c l hl ≤
              N.complex ∧
            physicalSectionScale c l '' (physicalSectionScale (-center) 1 ''
              closure (S.geometry.outer : Set (E (n+1)))) ⊆ closedBall x R ∧
            N.ShapeBound κ ∧ N.minDiameter ≤ N.maxDiameter ∧
            a*Q.scale m*I.ratio^(2*(I.intercept+I.slope*J)) ≤ N.minDiameter ∧
            N.maxDiameter ≤ Q.b*Q.scale m ∧
            topCellBoundaryContactFaces (n+1) (Q.domain m : Set (E (n+1))) N.complex =
              topCellBoundaryContactFaces (n+1) (Q.domain m : Set (E (n+1)))
                (Q.mesh m).complex := by
  obtain ⟨G⟩ := S.canonicalInsertionGeometry_exists hk I
  have hspace (J : ℕ) : (S.centeredCanonicalComplex hk I G.center J).space =
      convexHull ℝ (G.vertices : Set (E (n+1))) := by
    rw [centeredCanonicalComplex, physicalPlacedStageComplex_space,
      (I.input J).mesh.carrier_eq, G.body]
  have hfinite (J : ℕ) : (S.centeredCanonicalComplex hk I G.center J).faces.Finite :=
    simplicialComplexAffineImage_finite_faces (I.input J).mesh.complex (physicalSectionScaleAffine (-G.center) 1) (physicalSectionScale_injective _ (by norm_num)) (I.input J).mesh.finite_faces
  obtain ⟨ρ, hρ, aF, _, κF, _, haF, _, _, hfill⟩ :=
    exists_physicalHostCappedFillingFamily G.vertices G.originInterior
      G.boundary G.boundarySpace G.boundaryFinite G.boundarySupporting
      (S.centeredCanonicalComplex hk I G.center) hspace hfinite G.commonBoundary
      (fun J => I.ratio^(2*(I.intercept+I.slope*J)))
      (fun J => ⟨(I.input J).hPos, (I.input J).hLeOne⟩)
      I.minimum G.upper I.shape I.minimum_pos G.upper_pos G.diameter G.shape
      Q.b (Q.a/Q.shape) (div_pos Q.a_pos Q.shape_pos)
  obtain ⟨x, R, start, hR, hK, hKΩ, hhosts⟩ := Q.fixed_hosts
  let a := min 1 (min Q.a aF)
  have ha : 0 < a := lt_min zero_lt_one (lt_min Q.a_pos haF)
  have haOld : a ≤ Q.a := (min_le_right _ _).trans (min_le_left _ _)
  have haNew : a ≤ aF := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨G.center, x, R, start, ρ, hρ, a, max Q.shape κF, G.center_in_outer,
    hR, hK, hKΩ, ha, min_le_left _ _, Q.shape_pos.trans_le (le_max_left _ _), ?_⟩
  intro m hm
  obtain ⟨hKD, host, hhostBall, _, hhi, hradius⟩ := hhosts m hm
  have hhostD : simplicialTopCellHull (Q.mesh m).complex host ⊆
      (Q.domain m : Set (E (n+1))) :=
    hhostBall.trans (ball_subset_closedBall.trans hKD)
  let basis := physicalTopCellBasis (Q.mesh m).complex host
  have hhull : affineBasisHull basis =
      simplicialTopCellHull (Q.mesh m).complex host := by
    simp only [basis, affineBasisHull, range_physicalTopCellBasis, simplicialTopCellHull]
  obtain ⟨_, hcoreInside, _, _, _, _, _, hF⟩ :=
    hfill basis (Q.scale m) (Q.scale_pos m) (by rw [hhull]; exact hhi)
      (by rw [hhull]; exact hradius)
  have hbody : physicalSectionScale (simplexHostCenter basis) (Q.scale m*ρ) ''
      (physicalSectionScale (-G.center) 1 ''
        closure (S.geometry.outer : Set (E (n+1)))) ⊆ closedBall x R := by
    rw [← G.body]
    exact hcoreInside.trans (interior_subset.trans
      (hhull.subset.trans (hhostBall.trans ball_subset_closedBall)))
  have hOld := BoundaryFittedMesh.diameter_extrema_bounds (Q.mesh m) (Q.domain_nonempty m)
    (Q.a*Q.scale m) (Q.b*Q.scale m) (Q.mesh_bounds m).1
  refine ⟨hKD, host, ?_⟩
  intro J
  obtain ⟨F, hFspace, hFfinite, _, hFfaces, _, hFouter, hFdiam, hFshape⟩ := hF J
  let N := affineReplaceMesh (Q.mesh m) host hhostD F hFfinite hFspace hFouter
  have hFN : F ≤ N.complex :=
    affineReplaceMesh_filling_le (Q.mesh m) host hhostD F hFfinite hFspace hFouter
  have hretain : physicalPlacedStageComplex
      (S.centeredCanonicalComplex hk I G.center J) (simplexHostCenter basis)
      (Q.scale m*ρ) (mul_pos (Q.scale_pos m) hρ) ≤ N.complex := by
    intro s hs
    apply hFN
    change s ∈ F.faces
    rw [hFfaces]
    exact Or.inl hs
  have hNshape : N.ShapeBound (max Q.shape κF) :=
    affineReplaceMesh_shape (Q.mesh m) host hhostD F hFfinite hFspace hFouter
      (Q.mesh_bounds m).2 hFshape
  obtain ⟨hminmax, hmin, hmax⟩ := affineReplaceMesh_extrema
    (Q.mesh m) host hhostD F hFfinite hFspace hFouter (Q.domain_nonempty m)
    (aF*Q.scale m*I.ratio^(2*(I.intercept+I.slope*J))) (Q.b*Q.scale m)
    (fun s hs hc => ⟨(hFdiam s hs hc).1,
      (affineFilling_face_diameter_le (Q.mesh m).complex host F
        (hFspace.trans hhull) hs).trans hhi⟩)
  refine ⟨N, hretain, hbody, hNshape, hminmax, ?_,
    hmax.trans (max_le hOld.2.2 le_rfl), ?_⟩
  · refine le_trans ?_ hmin
    apply le_min
    · calc
        a*Q.scale m*I.ratio^(2*(I.intercept+I.slope*J)) ≤ a*Q.scale m :=
          mul_le_of_le_one_right (mul_nonneg ha.le (Q.scale_pos m).le) (I.input J).hLeOne
        _ ≤ Q.a*Q.scale m := mul_le_mul_of_nonneg_right haOld (Q.scale_pos m).le
        _ ≤ (Q.mesh m).minDiameter := hOld.2.1
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right haNew (Q.scale_pos m).le) (I.input J).hPos.le
  · exact affineReplaceMesh_boundary_contacts
      (Q.mesh m) host hhostD F hFfinite hFspace hFouter

theorem canonicalCore_exact_clearance_insertions
    (Ω : TopologicalSpace.Opens (E (n+1))) (Q : ExactClearanceHierarchy Ω) :
    ∃ (center x : E (n+1)) (R : ℝ) (start : ℕ) (ρ : ℝ) (hρ : 0 < ρ) (a κ : ℝ),
      center ∈ (S.geometry.outer : Set (E (n+1))) ∧
      0 < R ∧ IsCompact (closedBall x R) ∧ closedBall x R ⊆ (Ω : Set (E (n+1))) ∧
      0 < a ∧ a ≤ 1 ∧ 0 < κ ∧
      ∀ m, start ≤ m →
        closedBall x R ⊆ (Q.domain m : Set (E (n+1))) ∧
        ∃ host : simplicialTopCells (Q.mesh m).complex,
          ∀ J, ∃ N : BoundaryFittedMesh (Q.domain m),
            let c := simplexHostCenter (physicalTopCellBasis (Q.mesh m).complex host)
            let l := Q.scale m * ρ
            let hl := mul_pos (Q.scale_pos m) hρ
            physicalPlacedStageComplex (S.centeredCanonicalComplex hk I center J) c l hl ≤
              N.complex ∧
            physicalSectionScale c l '' (physicalSectionScale (-center) 1 ''
              closure (S.geometry.outer : Set (E (n+1)))) ⊆ closedBall x R ∧
            N.ShapeBound κ ∧ N.minDiameter ≤ N.maxDiameter ∧
            a*Q.scale m*I.ratio^(2*(I.intercept+I.slope*J)) ≤ N.minDiameter ∧
            N.maxDiameter ≤ Q.b*Q.scale m ∧
            topCellBoundaryContactFaces (n+1) (Q.domain m : Set (E (n+1))) N.complex =
              topCellBoundaryContactFaces (n+1) (Q.domain m : Set (E (n+1)))
                (Q.mesh m).complex :=
  S.canonicalCore_moving_insertions hk I Ω Q.moving

end EnclosedSeed
end RitzPk.Completion
