import RitzPk.Completion.Core.AffineInsertionGeometry

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open RitzMain.Geometry RitzMain.Geometry.Collar RitzMain.Geometry.OrderedRefinement
open Set Metric
open scoped Classical

variable {n : ℕ} {Ω : TopologicalSpace.Opens (E (n+1))}

/-- Uniform actual meshes with a literal complete core at each
generation. The minimum bound is derived from the old hierarchy minimum
and the inserted-cell bound, and the original actual Ω is retained. -/
theorem affineHierarchy_insert_fixed_boundary_family
    (M₀ : BoundaryFittedMesh Ω) (H : AffineHierarchy Ω M₀)
    (hne : (Ω : Set (E (n+1))).Nonempty)
    (V : Finset (E (n+1)))
    (h0 : (0 : E (n+1)) ∈ interior (convexHull ℝ (V : Set (E (n+1)))))
    (B : _root_.Geometry.SimplicialComplex ℝ (E (n+1)))
    (hBspace : B.space = frontier (convexHull ℝ (V : Set (E (n+1)))))
    (hBfinite : B.faces.Finite)
    (hBsub : ∀ s ∈ B.faces,
      ∃ G ∈ properSupportingFaces (convexHull ℝ (V : Set (E (n+1)))),
        (s : Set (E (n+1))) ⊆ G)
    (core : ℕ → _root_.Geometry.SimplicialComplex ℝ (E (n+1)))
    (hspace : ∀ J, (core J).space = convexHull ℝ (V : Set (E (n+1))))
    (hfinite : ∀ J, (core J).faces.Finite) (hboundary : ∀ J, B ≤ core J)
    (q : ℕ → ℝ) (hq : ∀ J, 0 < q J ∧ q J ≤ 1)
    (aC bC κC : ℝ) (haC : 0 < aC) (hbC : 0 < bC)
    (hdiam : ∀ J s, s ∈ (core J).faces → s.card = (n+1)+1 →
      aC*q J ≤ Metric.diam (convexHull ℝ (s : Set (E (n+1)))) ∧
        Metric.diam (convexHull ℝ (s : Set (E (n+1)))) ≤ bC)
    (hshape : ∀ J, fullFacePhysicalShapeBound (n+1) (core J) κC) :
    ∃ (x : E (n+1)) (R : ℝ) (start : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
      (a b κ : ℝ),
      0 < R ∧ IsCompact (closedBall x R) ∧ closedBall x R ⊆ (Ω : Set (E (n+1))) ∧
      0 < a ∧ a ≤ 1 ∧ 0 < b ∧ 0 < κ ∧
      ∀ m, start ≤ m → ∃ host : simplicialTopCells (H.mesh m).complex,
        simplicialTopCellHull (H.mesh m).complex host ⊆ ball x R ∧
        ∀ J, ∃ N : BoundaryFittedMesh Ω,
          let c := simplexHostCenter (physicalTopCellBasis (H.mesh m).complex host)
          let l := dyadic m * ρ
          let hl := mul_pos (dyadic_pos m) hρ
          physicalPlacedStageComplex (core J) c l hl ≤ N.complex ∧
          physicalSectionScale c l '' convexHull ℝ (V : Set (E (n+1))) ⊆ closedBall x R ∧
          N.ShapeBound κ ∧ N.minDiameter ≤ N.maxDiameter ∧
          a*dyadic m*q J ≤ N.minDiameter ∧ N.maxDiameter ≤ b*dyadic m := by
  obtain ⟨x, R, start, hR, hK, hKΩ, hhosts⟩ :=
    AffineHierarchy.exists_fixed_interior_hosts M₀ H hne
  obtain ⟨ρ, hρ, aF, bF, κF, count, haF, hbF, hκF, hfill⟩ :=
    exists_physicalHostCappedFillingFamily V h0 B hBspace hBfinite hBsub
      core hspace hfinite hboundary q hq aC bC κC haC hbC hdiam hshape
      H.b (H.a/H.shape) (div_pos H.a_pos H.shape_pos)
  let a := min 1 (min H.a aF)
  let b := max H.b bF
  let κ := max H.shape κF
  have ha : 0 < a := lt_min (by norm_num) (lt_min H.a_pos haF)
  have haOld : a ≤ H.a := (min_le_right _ _).trans (min_le_left _ _)
  have haNew : a ≤ aF := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨x, R, start, ρ, hρ, a, b, κ, hR, hK, hKΩ, ha, min_le_left _ _,
    H.b_pos.trans_le (le_max_left _ _), H.shape_pos.trans_le (le_max_left _ _), ?_⟩
  intro m hm
  obtain ⟨host, hhostBall, hlo, hhi, hradius⟩ := hhosts m hm
  have hhostΩ : simplicialTopCellHull (H.mesh m).complex host ⊆
      (Ω : Set (E (n+1))) := hhostBall.trans (ball_subset_closedBall.trans hKΩ)
  let basis := physicalTopCellBasis (H.mesh m).complex host
  have hhull : affineBasisHull basis = simplicialTopCellHull (H.mesh m).complex host := by
    simp only [basis, affineBasisHull, range_physicalTopCellBasis, simplicialTopCellHull]
  obtain ⟨C, hcoreInside, hCspace, hCfinite, hCinner, hCouter, hCbounds, hF⟩ :=
    hfill basis (dyadic m) (dyadic_pos m) (by rw [hhull]; exact hhi)
      (by rw [hhull]; exact hradius)
  refine ⟨host, hhostBall, ?_⟩
  intro J
  obtain ⟨F, hFspace, hFfinite, hCF, hFfaces, hFrestrict, hFouter, hFdiam, hFshape⟩ := hF J
  let N := affineReplaceMesh (H.mesh m) host hhostΩ F hFfinite hFspace hFouter
  have hFN : F ≤ N.complex :=
    affineReplaceMesh_filling_le (H.mesh m) host hhostΩ F hFfinite hFspace hFouter
  have hretained : physicalPlacedStageComplex (core J) (simplexHostCenter basis)
      (dyadic m*ρ) (mul_pos (dyadic_pos m) hρ) ≤ N.complex := by
    intro s hs
    apply hFN
    change s ∈ F.faces
    rw [hFfaces]
    exact Or.inl hs
  have hsupport : physicalSectionScale (simplexHostCenter basis) (dyadic m*ρ) ''
      convexHull ℝ (V : Set (E (n+1))) ⊆ closedBall x R :=
    hcoreInside.trans
      (interior_subset.trans (hhull.symm ▸ hhostBall.trans ball_subset_closedBall))
  have hNshape : N.ShapeBound κ :=
    affineReplaceMesh_shape (H.mesh m) host hhostΩ F hFfinite hFspace hFouter
      (H.shapeBound m) hFshape
  obtain ⟨hminmax, hmin, hmax⟩ := affineReplaceMesh_extrema
    (H.mesh m) host hhostΩ F hFfinite hFspace hFouter hne
      (aF*dyadic m*q J) (bF*dyadic m) hFdiam
  have hOld := BoundaryFittedMesh.diameter_extrema_bounds (H.mesh m) hne
    (H.a*dyadic m) (H.b*dyadic m) (H.diameter m)
  refine ⟨N, hretained, hsupport, hNshape, hminmax, ?_, ?_⟩
  · apply le_trans _ hmin
    apply le_min
    · calc
        a*dyadic m*q J ≤ a*dyadic m :=
          mul_le_of_le_one_right (mul_nonneg ha.le (dyadic_pos m).le) (hq J).2
        _ ≤ H.a*dyadic m := mul_le_mul_of_nonneg_right haOld (dyadic_pos m).le
        _ ≤ (H.mesh m).minDiameter := hOld.2.1
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right haNew (dyadic_pos m).le) (hq J).1.le
  · apply hmax.trans
    apply max_le
    · exact hOld.2.2.trans
        (mul_le_mul_of_nonneg_right (le_max_left H.b bF) (dyadic_pos m).le)
    · exact mul_le_mul_of_nonneg_right (le_max_right H.b bF) (dyadic_pos m).le

end RitzPk.Completion
