import RitzPk.PreservedHostFaces

/-! # Keep the filling and the strict inclusion at every background level -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open RitzMain.Geometry RitzMain.Geometry.Collar RitzMain.Geometry.OrderedRefinement
open Set Metric
open scoped Classical

variable {n : ℕ} {Ω : TopologicalSpace.Opens (E (n+1))}

theorem background_insert_with_faces
    (G : AdmissibleRitzBackground Ω)
    (hΩ : Bornology.IsBounded (Ω : Set (E (n+1))))
    (hne : (Ω : Set (E (n+1))).Nonempty)
    (V : Finset (E (n+1)))
    (h0 : (0 : E (n+1)) ∈ interior (convexHull ℝ (V : Set (E (n+1)))))
    (B : _root_.Geometry.SimplicialComplex ℝ (E (n+1)))
    (hBspace : B.space = frontier (convexHull ℝ (V : Set (E (n+1)))))
    (hBfinite : B.faces.Finite)
    (hBsub : ∀ s ∈ B.faces,
      ∃ A ∈ properSupportingFaces (convexHull ℝ (V : Set (E (n+1)))),
        (s : Set (E (n+1))) ⊆ A)
    (core : ℕ → _root_.Geometry.SimplicialComplex ℝ (E (n+1)))
    (hspace : ∀ J, (core J).space = convexHull ℝ (V : Set (E (n+1))))
    (hfinite : ∀ J, (core J).faces.Finite) (hboundary : ∀ J, B ≤ core J)
    (q : ℕ → ℝ) (hq : ∀ J, 0 < q J ∧ q J ≤ 1)
    (aC bC κC : ℝ) (haC : 0 < aC) (hbC : 0 < bC)
    (hdiam : ∀ J s, s ∈ (core J).faces → s.card = (n+1)+1 →
      aC*q J ≤ diam (convexHull ℝ (s : Set (E (n+1)))) ∧
        diam (convexHull ℝ (s : Set (E (n+1)))) ≤ bC)
    (hshape : ∀ J, fullFacePhysicalShapeBound (n+1) (core J) κC) :
    ∃ (x : E (n+1)) (R : ℝ) (start : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
      (a b κ : ℝ),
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
            physicalPlacedStageComplex (core J) c l hl ≤ N.complex ∧
            physicalSectionScale c l '' convexHull ℝ (V : Set (E (n+1))) ⊆
              interior (simplicialTopCellHull (backgroundMesh G m).complex host) ∧
            (∃ F : _root_.Geometry.SimplicialComplex ℝ (E (n+1)),
              F.faces.Finite ∧ F.space = simplicialTopCellHull (backgroundMesh G m).complex host ∧
              restrictComplex F (frontier (simplicialTopCellHull (backgroundMesh G m).complex host)) =
                simplexBoundaryComplex (physicalTopCellBasis (backgroundMesh G m).complex host) ∧
              ∀ t, t ∈ N.complex.faces ↔
                (t ∈ (backgroundMesh G m).complex.faces ∧ t ≠ host.val) ∨ t ∈ F.faces) ∧
            N.ShapeBound κ ∧ N.minDiameter ≤ N.maxDiameter ∧
            a*dyadic m*q J ≤ N.minDiameter ∧ N.maxDiameter ≤ b*dyadic m ∧
            topCellBoundaryContactFaces (n+1) (backgroundDomain G m : Set (E (n+1)))
              N.complex =
            topCellBoundaryContactFaces (n+1) (backgroundDomain G m : Set (E (n+1)))
              (backgroundMesh G m).complex := by
  obtain ⟨x, R, start, hR, hK, hKΩ, hhosts⟩ :=
    exists_fixed_background_hosts G (by omega) hΩ hne
  obtain ⟨ρ, hρ, aF, bF, κF, count, haF, hbF, hκF, hfill⟩ :=
    exists_physicalHostCappedFillingFamily V h0 B hBspace hBfinite hBsub
      core hspace hfinite hboundary q hq aC bC κC haC hbC hdiam hshape
      (backgroundUpper G) (backgroundLower G/G.κ₀)
      (div_pos (backgroundLower_pos G) G.κ₀_pos)
  let a := min 1 (min (backgroundLower G) aF)
  let b := max (backgroundUpper G) bF
  let κ := max G.κ₀ κF
  have ha : 0 < a := lt_min (by norm_num) (lt_min (backgroundLower_pos G) haF)
  have haOld : a ≤ backgroundLower G := (min_le_right _ _).trans (min_le_left _ _)
  have haNew : a ≤ aF := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨x, R, start, ρ, hρ, a, b, κ, hR, hK, hKΩ, ha, min_le_left _ _,
    (backgroundUpper_pos G).trans_le (le_max_left _ _),
    G.κ₀_pos.trans_le (le_max_left _ _), ?_⟩
  intro m hm
  obtain ⟨hKD, host, hhostBall, hlo, hhi, hradius⟩ := hhosts m hm
  have hDne : (backgroundDomain G m : Set (E (n+1))).Nonempty :=
    ⟨x, hKD (mem_closedBall_self hR.le)⟩
  have hhostD : simplicialTopCellHull (backgroundMesh G m).complex host ⊆
      (backgroundDomain G m : Set (E (n+1))) :=
    hhostBall.trans (ball_subset_closedBall.trans hKD)
  let basis := physicalTopCellBasis (backgroundMesh G m).complex host
  have hhull : affineBasisHull basis =
      simplicialTopCellHull (backgroundMesh G m).complex host := by
    simp only [basis, affineBasisHull, range_physicalTopCellBasis, simplicialTopCellHull]
  obtain ⟨C, hcoreInside, hCspace, hCfinite, hCinner, hCouter, hCbounds, hF⟩ :=
    hfill basis (dyadic m) (dyadic_pos m) (by rw [hhull]; exact hhi)
      (by rw [hhull]; exact hradius)
  refine ⟨hKD, host, hhostBall, ?_⟩
  intro J
  obtain ⟨F, hFspace, hFfinite, hCF, hFfaces, hFrestrict, hFouter, hFdiam, hFshape⟩ := hF J
  let N := affineReplaceMesh (backgroundMesh G m) host hhostD F hFfinite hFspace hFouter
  have hFN : F ≤ N.complex :=
    affineReplaceMesh_filling_le (backgroundMesh G m) host hhostD F hFfinite hFspace hFouter
  have hretained : physicalPlacedStageComplex (core J) (simplexHostCenter basis)
      (dyadic m*ρ) (mul_pos (dyadic_pos m) hρ) ≤ N.complex := by
    intro s hs
    apply hFN
    change s ∈ F.faces
    rw [hFfaces]
    exact Or.inl hs
  have hsupport : physicalSectionScale (simplexHostCenter basis) (dyadic m*ρ) ''
      convexHull ℝ (V : Set (E (n+1))) ⊆
      interior (simplicialTopCellHull (backgroundMesh G m).complex host) := by
    rw [← hhull]
    exact hcoreInside
  have hNshape : N.ShapeBound κ :=
    affineReplaceMesh_shape (backgroundMesh G m) host hhostD F hFfinite hFspace hFouter
      (backgroundMesh_shape G m) hFshape
  obtain ⟨hminmax, hmin, hmax⟩ := affineReplaceMesh_extrema
    (backgroundMesh G m) host hhostD F hFfinite hFspace hFouter hDne
      (aF*dyadic m*q J) (bF*dyadic m) hFdiam
  have hOld := BoundaryFittedMesh.diameter_extrema_bounds (backgroundMesh G m) hDne
    (backgroundLower G*dyadic m) (backgroundUpper G*dyadic m) (backgroundMesh_diameter G m)
  refine ⟨N, hretained, hsupport, ?_, hNshape, hminmax, ?_, ?_, ?_⟩
  · refine ⟨F,hFfinite,?_,?_,affineReplaceMesh_mem_faces (backgroundMesh G m) host
        hhostD F hFfinite hFspace hFouter⟩
    · rw [← hhull]
      exact hFspace
    · rw [← hhull]
      exact hFouter
  · apply le_trans _ hmin
    apply le_min
    · calc
        a*dyadic m*q J ≤ a*dyadic m :=
          mul_le_of_le_one_right (mul_nonneg ha.le (dyadic_pos m).le) (hq J).2
        _ ≤ backgroundLower G*dyadic m :=
          mul_le_mul_of_nonneg_right haOld (dyadic_pos m).le
        _ ≤ (backgroundMesh G m).minDiameter := hOld.2.1
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right haNew (dyadic_pos m).le) (hq J).1.le
  · apply hmax.trans
    apply max_le
    · exact hOld.2.2.trans
        (mul_le_mul_of_nonneg_right (le_max_left (backgroundUpper G) bF) (dyadic_pos m).le)
    · exact mul_le_mul_of_nonneg_right (le_max_right (backgroundUpper G) bF) (dyadic_pos m).le
  · exact affineReplaceMesh_boundary_contacts
      (backgroundMesh G m) host hhostD F hFfinite hFspace hFouter

end RitzPk.Completion
