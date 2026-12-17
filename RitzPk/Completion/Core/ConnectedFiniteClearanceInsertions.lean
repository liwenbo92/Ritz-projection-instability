import RitzPk.Completion.Geometry.ConnectedFiniteClearanceHierarchy
import RitzPk.Completion.Core.ClearanceInsertionFamily
import RitzPk.Completion.Core.AffineInsertionCanonicalGeometry

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion
open RitzMain.Geometry.OrderedRefinement (simplexHostCenter)
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open RitzMain.Geometry RitzMain.Geometry.Collar Set Metric
open RitzPk.Completion.Geometry
open scoped Classical

variable {n k : ℕ}

namespace EnclosedSeed
variable (S : EnclosedSeed (n+1) k) (hk : 0<k) (I : S.CanonicalInputs hk)

/-- Uniformity concerns the physical shape constant, not the enclosing
simplex's absolute scale. The full inserted tree and all exterior cells
are actually constructed at every late level and canonical generation. -/
theorem uniformShape_connected_finite_clearance_insertions (κold : ℝ) (hκold : 0<κold) :
    ∃ (center : E (n+1)) (ρ κ : ℝ), 0<ρ ∧ 0<κ ∧
      center ∈ (S.geometry.outer : Set (E (n+1))) ∧
      ∀ (Ω : TopologicalSpace.Opens (E (n+1))) (Q : ConnectedFiniteClearanceHierarchy Ω),
        Q.shape ≤ κold →
        ∃ (x : E (n+1)) (R : ℝ) (start : ℕ) (a b : ℝ),
          0<R ∧ IsCompact (closedBall x R) ∧ closedBall x R ⊆ (Ω : Set (E (n+1))) ∧
          0<a ∧ a≤1 ∧ 0<b ∧
          ∀ m, start≤m →
            closedBall x R ⊆ (Q.domain m : Set (E (n+1))) ∧
            ∃ host : simplicialTopCells (Q.mesh m).complex,
              simplicialTopCellHull (Q.mesh m).complex host ⊆ ball x R ∧
              ∀ J, ∃ N : BoundaryFittedMesh (Q.domain m),
                let H := Metric.diam (simplicialTopCellHull (Q.mesh m).complex host)
                let c := simplexHostCenter (physicalTopCellBasis (Q.mesh m).complex host)
                ∃ hr : 0<H*ρ,
                  physicalPlacedStageComplex (S.centeredCanonicalComplex hk I center J)
                    c (H*ρ) hr ≤ N.complex ∧
                  physicalSectionScale c (H*ρ) '' (physicalSectionScale (-center) 1 ''
                    closure (S.geometry.outer : Set (E (n+1)))) ⊆ closedBall x R ∧
                  N.ShapeBound κ ∧ N.minDiameter≤N.maxDiameter ∧
                  a*Q.scale m*I.ratio^(2*(I.intercept+I.slope*J))≤N.minDiameter ∧
                  N.maxDiameter≤b*Q.scale m ∧
                  topCellBoundaryContactFaces (n+1) (Q.domain m : Set (E (n+1))) N.complex =
                    topCellBoundaryContactFaces (n+1) (Q.domain m : Set (E (n+1)))
                      (Q.mesh m).complex := by
  obtain ⟨G⟩ := S.canonicalInsertionGeometry_exists hk I
  have hspace (J : ℕ) : (S.centeredCanonicalComplex hk I G.center J).space =
      convexHull ℝ (G.vertices : Set (E (n+1))) := by
    rw [centeredCanonicalComplex,physicalPlacedStageComplex_space,
      (I.input J).mesh.carrier_eq,G.body]
  have hfinite (J : ℕ) : (S.centeredCanonicalComplex hk I G.center J).faces.Finite :=
    simplicialComplexAffineImage_finite_faces (I.input J).mesh.complex (physicalSectionScaleAffine (-G.center) 1) (physicalSectionScale_injective _ (by norm_num)) (I.input J).mesh.finite_faces
  obtain ⟨ρ,hρ,aF,bF,κF,count,haF,hbF,hκF,hfill⟩ :=
    exists_physicalHostCappedFillingFamily G.vertices G.originInterior
      G.boundary G.boundarySpace G.boundaryFinite G.boundarySupporting
      (S.centeredCanonicalComplex hk I G.center) hspace hfinite G.commonBoundary
      (fun J => I.ratio^(2*(I.intercept+I.slope*J)))
      (fun J => ⟨(I.input J).hPos,(I.input J).hLeOne⟩)
      I.minimum G.upper I.shape I.minimum_pos G.upper_pos G.diameter G.shape
      1 κold⁻¹ (inv_pos.mpr hκold)
  let κ := max κold κF
  refine ⟨G.center,ρ,κ,hρ,hκold.trans_le (le_max_left _ _),G.center_in_outer,?_⟩
  intro Ω Q hQ
  obtain ⟨x,R,start,hR,hK,hKΩ,hhosts⟩ := Q.fixed_hosts
  let a := min 1 (min Q.a (aF*Q.a))
  let b := max Q.b (bF*Q.b)
  have ha : 0<a := lt_min (by norm_num) (lt_min Q.a_pos (mul_pos haF Q.a_pos))
  have haOld : a≤Q.a := (min_le_right _ _).trans (min_le_left _ _)
  have haNew : a≤aF*Q.a := (min_le_right _ _).trans (min_le_right _ _)
  have hb : 0<b := Q.b_pos.trans_le (le_max_left _ _)
  refine ⟨x,R,start,a,b,hR,hK,hKΩ,ha,min_le_left _ _,hb,?_⟩
  intro m hm
  obtain ⟨hKD,host,hhostBall,hlo,hhi,_⟩ := hhosts m hm
  let H := Metric.diam (simplicialTopCellHull (Q.mesh m).complex host)
  have hH : 0<H := (mul_pos Q.a_pos (Q.scale_pos m)).trans_le hlo
  have hDne : (Q.domain m : Set (E (n+1))).Nonempty :=
    ⟨x,hKD (mem_closedBall_self hR.le)⟩
  have hhostD : simplicialTopCellHull (Q.mesh m).complex host ⊆
      (Q.domain m : Set (E (n+1))) :=
    hhostBall.trans (ball_subset_closedBall.trans hKD)
  let basis := physicalTopCellBasis (Q.mesh m).complex host
  have hhull : affineBasisHull basis =
      simplicialTopCellHull (Q.mesh m).complex host := by
    simp only [basis,affineBasisHull,range_physicalTopCellBasis,simplicialTopCellHull]
  have hshapeOld : (Q.mesh m).ShapeBound κold := by
    intro s
    exact ⟨((Q.mesh_bounds m).2 s).1,((Q.mesh_bounds m).2 s).2.trans hQ⟩
  have hradius : κold⁻¹*H ≤ physicalInradius (affineBasisHull basis) := by
    rw [hhull,inv_mul_eq_div]
    apply (div_le_iff₀ hκold).mpr
    simpa only [mul_comm] using
      (div_le_iff₀ (hshapeOld host).1).mp (hshapeOld host).2
  obtain ⟨C,hcoreInside,hCspace,hCfinite,hCinner,hCouter,hCbounds,hF⟩ :=
    hfill basis H hH (by rw [hhull,one_mul]) hradius
  refine ⟨hKD,host,hhostBall,?_⟩
  intro J
  obtain ⟨F,hFspace,hFfinite,hCF,hFfaces,hFrestrict,hFouter,hFdiam,hFshape⟩ := hF J
  let N := affineReplaceMesh (Q.mesh m) host hhostD F hFfinite hFspace hFouter
  have hFN : F≤N.complex :=
    affineReplaceMesh_filling_le (Q.mesh m) host hhostD F hFfinite hFspace hFouter
  have hretain : physicalPlacedStageComplex
      (S.centeredCanonicalComplex hk I G.center J) (simplexHostCenter basis)
      (H*ρ) (mul_pos hH hρ) ≤ N.complex := by
    intro s hs
    apply hFN
    change s ∈ F.faces
    rw [hFfaces]
    exact Or.inl hs
  have hbody : physicalSectionScale (simplexHostCenter basis) (H*ρ) ''
      (physicalSectionScale (-G.center) 1 ''
        closure (S.geometry.outer : Set (E (n+1)))) ⊆ closedBall x R := by
    rw [← G.body]
    exact hcoreInside.trans
      (interior_subset.trans (hhull.symm ▸ hhostBall.trans ball_subset_closedBall))
  have hNshape : N.ShapeBound κ :=
    affineReplaceMesh_shape (Q.mesh m) host hhostD F hFfinite hFspace hFouter
      hshapeOld hFshape
  obtain ⟨hminmax,hmin,hmax⟩ := affineReplaceMesh_extrema
    (Q.mesh m) host hhostD F hFfinite hFspace hFouter hDne
      (aF*H*I.ratio^(2*(I.intercept+I.slope*J))) (bF*H) hFdiam
  have hOld := Q.extrema m
  refine ⟨N,mul_pos hH hρ,hretain,hbody,hNshape,hminmax,?_,?_,?_⟩
  · apply le_trans _ hmin
    apply le_min
    · calc
        a*Q.scale m*I.ratio^(2*(I.intercept+I.slope*J)) ≤ a*Q.scale m :=
          mul_le_of_le_one_right (mul_nonneg ha.le (Q.scale_pos m).le) (I.input J).hLeOne
        _ ≤ Q.a*Q.scale m := mul_le_mul_of_nonneg_right haOld (Q.scale_pos m).le
        _ ≤ (Q.mesh m).minDiameter := hOld.2.1
    · calc
        a*Q.scale m*I.ratio^(2*(I.intercept+I.slope*J)) ≤
            (aF*Q.a)*Q.scale m*I.ratio^(2*(I.intercept+I.slope*J)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right haNew (Q.scale_pos m).le) (I.input J).hPos.le
        _ = (aF*(Q.a*Q.scale m))*I.ratio^(2*(I.intercept+I.slope*J)) := by ring
        _ ≤ (aF*H)*I.ratio^(2*(I.intercept+I.slope*J)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlo haF.le) (I.input J).hPos.le
  · apply hmax.trans
    apply max_le
    · exact hOld.2.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Q.scale_pos m).le)
    · calc
        bF*H ≤ bF*(Q.b*Q.scale m) := mul_le_mul_of_nonneg_left hhi hbF.le
        _ = (bF*Q.b)*Q.scale m := by ring
        _ ≤ b*Q.scale m := mul_le_mul_of_nonneg_right (le_max_right _ _) (Q.scale_pos m).le
  · exact affineReplaceMesh_boundary_contacts
      (Q.mesh m) host hhostD F hFfinite hFspace hFouter

end EnclosedSeed
end RitzPk.Completion
