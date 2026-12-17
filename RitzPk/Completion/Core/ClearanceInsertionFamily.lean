import RitzPk.Completion.Geometry.ClearanceHosts
import RitzPk.Completion.Core.BackgroundInsertionFamily

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open RitzMain.Geometry RitzMain.Geometry.Collar RitzMain.Geometry.OrderedRefinement
open RitzPk.Completion.Geometry Set Metric
open scoped Classical

variable {n : ℕ} {Ω : TopologicalSpace.Opens (E (n+1))}

theorem clearance_insert_fixed_boundary_family
    (Q : DyadicClearanceHierarchy Ω)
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
        closedBall x R ⊆ (Q.domain m : Set (E (n+1))) ∧
        ∃ host : simplicialTopCells (Q.mesh m).complex,
          simplicialTopCellHull (Q.mesh m).complex host ⊆ ball x R ∧
          ∀ J, ∃ N : BoundaryFittedMesh (Q.domain m),
            let c := simplexHostCenter (physicalTopCellBasis (Q.mesh m).complex host)
            let l := Q.scale m * ρ
            let hl := mul_pos (Q.scale_pos m) hρ
            physicalPlacedStageComplex (core J) c l hl ≤ N.complex ∧
            physicalSectionScale c l '' convexHull ℝ (V : Set (E (n+1))) ⊆ closedBall x R ∧
            N.ShapeBound κ ∧ N.minDiameter ≤ N.maxDiameter ∧
            a*Q.scale m*q J ≤ N.minDiameter ∧ N.maxDiameter ≤ b*Q.scale m ∧
            topCellBoundaryContactFaces (n+1) (Q.domain m : Set (E (n+1)))
              N.complex =
            topCellBoundaryContactFaces (n+1) (Q.domain m : Set (E (n+1)))
              (Q.mesh m).complex := by
  obtain ⟨x, R, start, hR, hK, hKΩ, hhosts⟩ :=
    Q.fixed_hosts
  obtain ⟨ρ, hρ, aF, bF, κF, count, haF, hbF, hκF, hfill⟩ :=
    exists_physicalHostCappedFillingFamily V h0 B hBspace hBfinite hBsub
      core hspace hfinite hboundary q hq aC bC κC haC hbC hdiam hshape
      (Q.b) (Q.a/Q.shape)
      (div_pos (Q.a_pos) Q.shape_pos)
  let a := min 1 (min (Q.a) aF)
  let b := max (Q.b) bF
  let κ := max Q.shape κF
  have ha : 0 < a := lt_min (by norm_num) (lt_min (Q.a_pos) haF)
  have haOld : a ≤ Q.a := (min_le_right _ _).trans (min_le_left _ _)
  have haNew : a ≤ aF := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨x, R, start, ρ, hρ, a, b, κ, hR, hK, hKΩ, ha, min_le_left _ _,
    (Q.b_pos).trans_le (le_max_left _ _),
    Q.shape_pos.trans_le (le_max_left _ _), ?_⟩
  intro m hm
  obtain ⟨hKD, host, hhostBall, hlo, hhi, hradius⟩ := hhosts m hm
  have hDne : (Q.domain m : Set (E (n+1))).Nonempty :=
    ⟨x, hKD (mem_closedBall_self hR.le)⟩
  have hhostD : simplicialTopCellHull (Q.mesh m).complex host ⊆
      (Q.domain m : Set (E (n+1))) :=
    hhostBall.trans (ball_subset_closedBall.trans hKD)
  let basis := physicalTopCellBasis (Q.mesh m).complex host
  have hhull : affineBasisHull basis =
      simplicialTopCellHull (Q.mesh m).complex host := by
    simp only [basis, affineBasisHull, range_physicalTopCellBasis, simplicialTopCellHull]
  obtain ⟨C, hcoreInside, hCspace, hCfinite, hCinner, hCouter, hCbounds, hF⟩ :=
    hfill basis (Q.scale m) (Q.scale_pos m) (by rw [hhull]; exact hhi)
      (by rw [hhull]; exact hradius)
  refine ⟨hKD, host, hhostBall, ?_⟩
  intro J
  obtain ⟨F, hFspace, hFfinite, hCF, hFfaces, hFrestrict, hFouter, hFdiam, hFshape⟩ := hF J
  let N := affineReplaceMesh (Q.mesh m) host hhostD F hFfinite hFspace hFouter
  have hFN : F ≤ N.complex :=
    affineReplaceMesh_filling_le (Q.mesh m) host hhostD F hFfinite hFspace hFouter
  have hretained : physicalPlacedStageComplex (core J) (simplexHostCenter basis)
      (Q.scale m*ρ) (mul_pos (Q.scale_pos m) hρ) ≤ N.complex := by
    intro s hs
    apply hFN
    change s ∈ F.faces
    rw [hFfaces]
    exact Or.inl hs
  have hsupport : physicalSectionScale (simplexHostCenter basis) (Q.scale m*ρ) ''
      convexHull ℝ (V : Set (E (n+1))) ⊆ closedBall x R :=
    hcoreInside.trans
      (interior_subset.trans (hhull.symm ▸ hhostBall.trans ball_subset_closedBall))
  have hNshape : N.ShapeBound κ :=
    affineReplaceMesh_shape (Q.mesh m) host hhostD F hFfinite hFspace hFouter
      ((Q.mesh_bounds m).2) hFshape
  obtain ⟨hminmax, hmin, hmax⟩ := affineReplaceMesh_extrema
    (Q.mesh m) host hhostD F hFfinite hFspace hFouter hDne
      (aF*Q.scale m*q J) (bF*Q.scale m) hFdiam
  have hOld := BoundaryFittedMesh.diameter_extrema_bounds (Q.mesh m) hDne
    (Q.a*Q.scale m) (Q.b*Q.scale m) ((Q.mesh_bounds m).1)
  refine ⟨N, hretained, hsupport, hNshape, hminmax, ?_, ?_, ?_⟩
  · apply le_trans _ hmin
    apply le_min
    · calc
        a*Q.scale m*q J ≤ a*Q.scale m :=
          mul_le_of_le_one_right (mul_nonneg ha.le (Q.scale_pos m).le) (hq J).2
        _ ≤ Q.a*Q.scale m :=
          mul_le_mul_of_nonneg_right haOld (Q.scale_pos m).le
        _ ≤ (Q.mesh m).minDiameter := hOld.2.1
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right haNew (Q.scale_pos m).le) (hq J).1.le
  · apply hmax.trans
    apply max_le
    · exact hOld.2.2.trans
        (mul_le_mul_of_nonneg_right (le_max_left (Q.b) bF) (Q.scale_pos m).le)
    · exact mul_le_mul_of_nonneg_right (le_max_right (Q.b) bF) (Q.scale_pos m).le
  · exact affineReplaceMesh_boundary_contacts
      (Q.mesh m) host hhostD F hFfinite hFspace hFouter

end RitzPk.Completion
