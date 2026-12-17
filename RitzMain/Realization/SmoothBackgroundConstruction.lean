import RitzMain.Realization.SmoothBackgroundData
import RitzMain.Realization.SmoothSignSeparatedDyadicGrids
import RitzMain.Realization.C2PhysicalMeshLevelGeometry
import RitzMain.Realization.SmoothCutHeightReceiving

set_option autoImplicit false
noncomputable section

namespace RitzMain.Analysis.Sobolev
open Set Metric Filter MeasureTheory RitzMain.Geometry
open RitzMain.Geometry.Collar RitzMain.Geometry.OrderedRefinement RitzMain.Geometry.SmoothCut
open RitzMain.Geometry.C2LevelRayData ScaleSelection
open scoped Topology ENNReal NNReal

set_option maxHeartbeats 3000000 in
theorem exists_smoothRitzBackground {d : ℕ} (hd : 2 ≤ d) (Ω : TopologicalSpace.Opens (E d))
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (hΩne : (Ω : Set (E d)).Nonempty)
    (hC2 : HasOneSidedC2Boundary (Ω : Set (E d))) : Nonempty (SmoothRitzBackground Ω) := by
  classical
  letI : NeZero d := ⟨by omega⟩
  letI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  letI : Nontrivial (E d) := inferInstance
  have hcompact := hΩ.isCompact_closure
  have hΓ := hcompact.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hΓne := bounded_open_frontier_nonempty (by omega) Ω hΩ hΩne
  obtain ⟨D⟩ := hC2.exists_C2LevelRayData Ω.isOpen hcompact
  obtain ⟨b, a₀, b₀, κ₀, δ, mGrid, hBox, ha₀, hb₀, hκ₀, hδ, hGrid⟩ :=
    D.exists_signSeparated_dyadic_grids hcompact
  let P := affineBasisHull b
  have hΩBox : (Ω : Set (E d)) ⊆ interior P := subset_closure.trans (subset_union_left.trans hBox)
  have hP : Convex ℝ P := convex_convexHull ℝ _
  have hInt : (interior P).Nonempty := affineBasisHull_interior_nonempty b
  have hCollar : D.outerSet ⊆ P :=
    (thickening_mono (by linarith : D.outerRadius ≤ D.outerRadius + 1) (frontier (Ω : Set (E d)))).trans
      (subset_union_right.trans (hBox.trans interior_subset))
  let Γ := Real.toNNReal κ₀
  let D₀ := Real.toNNReal b₀
  have hΓcoe : (Γ : ℝ) = κ₀ := Real.coe_toNNReal _ hκ₀.le
  have hDcoe : (D₀ : ℝ) = b₀ := Real.coe_toNNReal _ hb₀.le
  let A := D.derivativeLip * D₀ ^ 2 + 1
  have hA : D.derivativeLip * D₀ ^ 2 < A := lt_add_of_pos_right _ zero_lt_one
  obtain ⟨M, _, H₀, r, L, hH₀, hr, hGeometry⟩ :=
    D.exists_inward_geometry_of_physical_mesh Ω.isOpen hcompact hP hInt hCollar Γ D₀ A hA
  obtain ⟨ε, hε, hSides⟩ := D.exists_patchedVertexHeight_side_away Ω.isOpen hΓ hΓne
  let r₀ := a₀ / κ₀
  have hr₀ : 0 < r₀ := div_pos ha₀ hκ₀
  let Bheight := max δ ((D.ρLip : ℝ) * b₀)
  obtain ⟨a, bmax, κ, ha, hbmax, hκ, hCut⟩ :=
    exists_uniform_gridAffineCutMesh d b₀ r₀ δ Bheight hb₀ hr₀ hδ (le_max_left _ _)
  let Hsafe := min (H₀ : ℝ) (min 1 (ε / ((A : ℝ) + 1)))
  have hHsafe : 0 < Hsafe :=
    lt_min (by exact_mod_cast hH₀) (lt_min zero_lt_one (div_pos hε (by positivity)))
  obtain ⟨mSmall, hmSmall⟩ := eventually_atTop.mp
    (dyadic_tendsto_zero.eventually (Iio_mem_nhds hHsafe))
  let m₀ := max mGrid mSmall
  have hFine (m : ℕ) (hm : m₀ ≤ m) : Nonempty (SmoothDyadicLevel Ω m a bmax κ M r L) := by
    let H := dyadic m
    have hH : 0 < H := dyadic_pos m
    have hsmall : H < Hsafe := hmSmall m ((le_max_right _ _).trans hm)
    have hH1 : H ≤ 1 := hsmall.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    let h := Real.toNNReal H
    have hh : (h : ℝ) = H := Real.coe_toNNReal _ hH.le
    have hhpos : 0 < h := by exact_mod_cast (hh ▸ hH)
    have hh₀ : h ≤ H₀ := by
      have : (h : ℝ) ≤ (H₀ : ℝ) := hh.symm ▸ hsmall.le.trans (min_le_left _ _)
      exact_mod_cast this
    have hShift : (A : ℝ) * H ^ 2 < ε := by
      have he := hsmall.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have he' := (lt_div_iff₀ (by positivity : 0 < (A : ℝ) + 1)).mp he
      calc
        _ ≤ (A : ℝ) * H := mul_le_mul_of_nonneg_left
          (by nlinarith [mul_nonneg hH.le (sub_nonneg.mpr hH1)]) A.coe_nonneg
        _ ≤ H * ((A : ℝ) + 1) := by nlinarith
        _ < ε := he'
    obtain ⟨hSmallDiam, Fgrid, Q, hQs, hQf, -, -, hQd, hQκ, hGap⟩ :=
      hGrid A m ((le_max_left _ _).trans hm)
    have hDshape : fullFacePhysicalShapeBound d Q Γ := by simpa only [hΓcoe] using hQκ
    have hDdiam (s : Finset (E d)) (hs : s ∈ Q.faces) (hc : s.card = d + 1) :
        diam (convexHull ℝ (s : Set (E d))) ≤ (D₀ : ℝ) * (h : ℝ) := by
      rw [hDcoe, hh]
      exact (hQd s hs hc).2
    obtain ⟨-, -, -, -, -, e, k, he, hk, -, -, -, hInner, hComp, -, hHaus, hDeep, hEq, hSign, hChart⟩ :=
      hGeometry h hhpos hh₀ Q hQf hQs hDshape hDdiam
    let F := ambientHomeomorph he hk
    let Uset := F levelTimeOne '' (Ω : Set (E d))
    let U : TopologicalSpace.Opens (E d) := ⟨Uset, (F levelTimeOne).isOpenMap _ Ω.isOpen⟩
    have hInside : closure Uset ⊆ (Ω : Set (E d)) :=
      hInner levelTimeOne (by norm_num [levelTimeOne])
    have hAway (x : E d) (hx : x ∉ thickening (D.innerRadius / 2) (frontier (Ω : Set (E d)))) :
        x ∈ Uset ↔ x ∈ (Ω : Set (E d)) := by
      change x ∈ F levelTimeOne '' (Ω : Set (E d)) ↔ _
      rw [hEq]
      simp [hx]
    have hNear (x : E d) (hx : x ∈ thickening (D.innerRadius / 2) (frontier (Ω : Set (E d)))) :
        (x ∈ Uset ↔ simplicialNodalInterpolant Q D.ρ x < -((A : ℝ) * H ^ 2)) ∧
        (x ∈ frontier Uset ↔ simplicialNodalInterpolant Q D.ρ x = -((A : ℝ) * H ^ 2)) ∧
        (x ∉ closure Uset ↔ -((A : ℝ) * H ^ 2) < simplicialNodalInterpolant Q D.ρ x) := by
      simpa only [NNReal.coe_mul, NNReal.coe_pow, hh] using hSign x hx
    have hQsmall (s : simplicialTopCells Q) : diam (simplicialTopCellHull Q s) ≤ D.innerRadius / 4 :=
      ((hQd s.val s.property.1 s.property.2).2).trans hSmallDiam
    let v := D.patchedVertexHeight (A : ℝ) H
    have hFarSide := hSides A H A.coe_nonneg hShift
    have hDomain := D.patchedNodal_exact_cut_domain Ω.isOpen hΓne Q hQf hP hInt hQs
      (hΩBox.trans interior_subset) A H hFarSide hQsmall Uset U.isOpen hInside hAway hNear
    have hUgrid : gridNegativeSet Q v = Uset :=
      (gridNegativeSet_eq_simplicialNodal Q hQf hP hInt hQs v).trans hDomain.1.symm
    have hNZ (x : E d) (hx : x ∈ Q.vertices) : v x ≠ 0 := by
      have h := hGap {x} (Q.mem_vertices.mp hx) x (Finset.mem_singleton_self x)
      intro hzero
      rw [show D.patchedVertexHeight (A : ℝ) H x = 0 from hzero, abs_zero] at h
      exact (not_le_of_gt (mul_pos hδ hH)) h
    have hFit : gridNegativeSet Q v ⊆ interior Q.space := by
      rw [hUgrid, hQs]
      exact subset_closure.trans (hInside.trans hΩBox)
    have hGridBound (s : simplicialTopCells Q) :
        diam (simplicialTopCellHull Q s) ≤ b₀ * H ∧
          r₀ * H ≤ physicalInradius (simplicialTopCellHull Q s) := by
      obtain ⟨hLo, hHi⟩ := hQd s.val s.property.1 s.property.2
      obtain ⟨hPos, hRatio⟩ := hQκ s.val s.property.1 s.property.2
      refine ⟨hHi, ?_⟩
      change (a₀ / κ₀) * H ≤ physicalInradius (convexHull ℝ (s.val : Set (E d)))
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ hκ₀).mpr
      calc
        _ ≤ κ₀ * physicalInradius (convexHull ℝ (s.val : Set (E d))) :=
          hLo.trans ((div_le_iff₀ hPos).mp hRatio)
        _ = _ := mul_comm _ _
    have hHeight : GridCutCellHeightBounds Q v H δ Bheight :=
      D.patchedGridCutCellHeightBounds Ω.isOpen hΓne Q A H b₀ δ Bheight hH hδ
        (le_max_right _ _) hFarSide hQsmall (fun s => (hGridBound s).1) hGap
    obtain ⟨K, _, hKs, hKf, hKi, hKboundary, _, hKB⟩ :=
      hCut H hH Q hQf b hQs v hNZ hFit hGridBound hHeight
    let Mesh : BoundaryFittedMesh U := {
      complex := K
      finite_faces := hKf
      carrier_eq := by
        change K.space = closure Uset
        rw [hKs, hUgrid]
      interior_fit := fun s => by
        change interior (convexHull ℝ (s.val : Set (E d))) ⊆ Uset
        exact hUgrid ▸ hKi s.val s.property.1
      boundary_fit := by
        change ∀ x ∈ frontier Uset, ∃ s ∈ K.faces,
          x ∈ convexHull ℝ (s : Set (E d)) ∧ convexHull ℝ (s : Set (E d)) ⊆ frontier Uset
        simpa only [hUgrid] using hKboundary }
    have hLipChart : HasUniformLipschitzBoundary Uset r L := by
      refine ⟨hr, ?_⟩
      intro x hx
      obtain ⟨G, hGr, hGl⟩ := hChart levelTimeOne x hx
      exact ⟨G, hGr, hGl.lipschitzOnWith⟩
    exact ⟨{
      U := U
      mesh := Mesh
      diameters := fun s => let hB := (hKB s.val s.property.1 s.property.2).1; ⟨hB.1, hB.2.1⟩
      shape := fun s => (hKB s.val s.property.1 s.property.2).1.2.2.2
      compactClosure := hComp
      strictInner := hInside
      homeomorphic := ⟨(F levelTimeOne).image (Ω : Set (E d))⟩
      deep := by
        change deepInterior (Ω : Set (E d)) ((M : ℝ) * H ^ 2) ⊆ Uset
        simpa only [deepInterior, NNReal.coe_mul, NNReal.coe_pow, hh] using hDeep
      hausdorff := by
        change hausdorffEDist (frontier Uset) (frontier (Ω : Set (E d))) ≤ ENNReal.ofReal ((M : ℝ) * H ^ 2)
        simpa only [NNReal.coe_mul, NNReal.coe_pow, hh] using hHaus
      charts := hLipChart }⟩
  exact ⟨SmoothRitzBackground.of_levels Ω m₀ ha hbmax hκ M.coe_nonneg
    (fun m hm => Classical.choice (hFine m hm))⟩

end RitzMain.Analysis.Sobolev
