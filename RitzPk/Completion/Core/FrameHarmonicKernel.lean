import RitzPk.Certificates.ConnectedFrameObservation
import RitzPk.Completion.Core.FacetConnectivity
import RitzPk.Completion.Core.FacetChartAdapters
import RitzPk.Certificates.LocalHarmonicDetector
import RitzPk.Polynomial.HarmonicTransmission

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion
open RitzMain.Analysis.Sobolev Set MeasureTheory
open scoped BigOperators Distributions

variable {d k : ℕ}

/-- A chart on an actual relative-open part of a common interior facet.
The same oriented physical normal is used on both cell polynomials. -/
structure FacetCauchyPatch (G : PhysicalFrameGeometry d) (u : G.Fields k)
    (s t : G.Cell) where
  rotation : E d ≃ₗᵢ[ℝ] E d
  translation : E d
  coordinate : Fin d
  neighborhood : Set (E d)
  openNeighborhood : IsOpen neighborhood
  planeNonempty : ∃ z ∈ neighborhood, z coordinate = 0
  planeInside : ∀ z ∈ neighborhood, z coordinate = 0 →
    rigidAffineChart rotation translation z ∈ G.cells s ∩ G.cells t
  normalMatch : ∀ z ∈ neighborhood, z coordinate = 0 →
    directional (rotation (EuclideanSpace.basisFun (Fin d) ℝ coordinate))
      (u.val s).val (rigidAffineChart rotation translation z) =
    directional (rotation (EuclideanSpace.basisFun (Fin d) ℝ coordinate))
      (u.val t).val (rigidAffineChart rotation translation z)

/-- An actual analytic facet link and all smooth tests give the precise
ambient rigid chart consumed by polynomial Cauchy continuation. The same
physical normal is used on both sides; the supplied relation contains
only geometric cylinder inclusions, not flux or polynomial equality. -/
theorem facetCauchyPatch_of_interiorFacetLink {m : ℕ}
    (G : PhysicalFrameGeometry (m+1)) (u : G.Fields k)
    (htest : ∀ φ : TestFunction G.frame ℝ ⊤,
      smoothMatchedPair (φ : E (m+1) → ℝ) u = 0)
    {s t : G.Cell} (hlink : InteriorFacetLink G.frame G.cells s t) :
    Nonempty (FacetCauchyPatch G u s t) := by
  obtain ⟨hne, C, U, δ, hU, hδ, hminus, hplus, hopen⟩ := hlink
  have harmonic := G.frame_cell_harmonic_of_all_smooth_tests k u htest
  have hn := C.normal_jump_zero_of_matched_tests G.frame U u s t hne
    (simplicialTopCellHull_measurableSet G.frameMesh.complex)
    (boundaryFittedTopCells_aeDisjoint G.frameMesh) hδ
    hminus hplus hopen (harmonic s) (harmonic t) htest
  let V : Set (E (m+1)) := C.tangentialProjection ⁻¹' (U : Set (FacetBase m))
  have hV : IsOpen V := U.isOpen.preimage C.tangentialProjection_continuous
  have hVne : ∃ x ∈ V, x (Fin.last m) = 0 := by
    obtain ⟨y, hy⟩ := hU
    let x := (flatProductCoordinates m).symm (WithLp.toLp 2 (y, (0 : ℝ)))
    have hx : flatProductCoordinates m x = WithLp.toLp 2 (y, (0 : ℝ)) :=
      (flatProductCoordinates m).apply_symm_apply _
    refine ⟨x, ?_, ?_⟩
    · change C.tangentialProjection x ∈ U
      simpa [FlatFacetChart.tangentialProjection, hx] using hy
    · rw [← flatProductCoordinates_normal x, hx] <;> rfl
  refine ⟨{
    rotation := (flatProductCoordinates m).trans C.orthogonal
    translation := C.origin
    coordinate := Fin.last m
    neighborhood := V
    openNeighborhood := hV
    planeNonempty := hVne
    planeInside := ?_
    normalMatch := ?_ }⟩
  · intro z hz hplane
    rw [C.rigid_chart_on_plane z hplane]
    have hy : C.tangentialProjection z ∈ U := hz
    exact ⟨hminus ⟨(C.tangentialProjection z, 0), ⟨hy, by simp [hδ.le]⟩, rfl⟩,
      hplus ⟨(C.tangentialProjection z, 0), ⟨hy, by simp [hδ.le]⟩, rfl⟩⟩
  · intro z hz hplane
    rw [C.rigid_chart_on_plane z hplane]
    have hnormal : ((flatProductCoordinates m).trans C.orthogonal)
        (EuclideanSpace.basisFun (Fin (m+1)) ℝ (Fin.last m)) = C.normal := C.basis_last
    rw [hnormal]
    exact hn _ hz

theorem facetCauchyPatch_of_all_smooth_tests
    (hd : 2 ≤ d) (G : PhysicalFrameGeometry d) (u : G.Fields k)
    (htest : ∀ φ : TestFunction G.frame ℝ ⊤,
      smoothMatchedPair (φ : E d → ℝ) u = 0)
    {s t : G.Cell} (hadj : InteriorFacetAdjacent G.frameMesh s t) :
    Nonempty (FacetCauchyPatch G u s t) := by
  cases d with
  | zero => omega
  | succ m =>
      exact facetCauchyPatch_of_interiorFacetLink G u htest
        (interiorFacetLink_of_interiorFacetAdjacent G.frameMesh hadj)

/-- The complete harmonic polynomial Cauchy theorem identifies two
ambient polynomials from a real crossing patch. Equality is not merely
at nodes, almost everywhere on the facet, or in a chosen coefficient row. -/
theorem frame_cell_polynomials_eq_of_facet
    (hd : 2 ≤ d) (G : PhysicalFrameGeometry d) (u : G.Fields k)
    (htest : ∀ φ : TestFunction G.frame ℝ ⊤,
      smoothMatchedPair (φ : E d → ℝ) u = 0)
    {s t : G.Cell} (hadj : InteriorFacetAdjacent G.frameMesh s t) :
    (u.val s).val = (u.val t).val := by
  obtain ⟨C⟩ := facetCauchyPatch_of_all_smooth_tests hd G u htest hadj
  have harmonic := G.frame_cell_harmonic_of_all_smooth_tests k u htest
  apply harmonic_polynomials_eq_of_cauchy_in_rigid_chart
    C.rotation C.translation C.coordinate (u.val s).property (u.val t).property
    (harmonic s) (harmonic t) C.openNeighborhood C.planeNonempty
  · intro z hz hplane
    have hx := C.planeInside z hz hplane
    exact u.property s t _ hx.1 hx.2
  · exact C.normalMatch

/-- Full-facet propagation identifies every complete cell polynomial on
this connected ACTUAL frame. Removed cracks are never crossed merely
because they lie inside the closed carrier. -/
theorem frame_cell_polynomials_eq_of_all_smooth_tests
    (hd : 2 ≤ d) (G : PhysicalFrameGeometry d) (u : G.Fields k)
    (htest : ∀ φ : TestFunction G.frame ℝ ⊤,
      smoothMatchedPair (φ : E d → ℝ) u = 0) (s t : G.Cell) :
    (u.val s).val = (u.val t).val :=
  eq_of_facetPath (fun i => (u.val i).val)
    (fun i j hij => frame_cell_polynomials_eq_of_facet hd G u htest hij)
    (fullFacet_connected hd G.frameMesh G.frameConnected s t)

/-- The single polynomial is selected from a real full-dimensional frame
cell. Degree, harmonicity, and equality on every whole cell are retained. -/
theorem frame_globalHarmonic_of_all_smooth_tests
    (hd : 2 ≤ d) (G : PhysicalFrameGeometry d) (u : G.Fields k)
    (htest : ∀ φ : TestFunction G.frame ℝ ⊤,
      smoothMatchedPair (φ : E d → ℝ) u = 0) :
    ∃ P : totalDegreeSpace d k, polynomialLaplacian P.val = 0 ∧
      ∀ s : G.Cell, (u.val s).val = P.val := by
  obtain ⟨x, hx⟩ := G.frameConnected.nonempty
  obtain ⟨s, hs⟩ := mem_iUnion.mp
    (simplicialTopCellHull_cover G.frame G.frameMesh.complex
      G.frameMesh.finite_faces G.frameMesh.carrier_eq hx)
  exact ⟨u.val s,
    G.frame_cell_harmonic_of_all_smooth_tests k u htest s,
    fun t => frame_cell_polynomials_eq_of_all_smooth_tests hd G u htest t s⟩

/-- Partition identity for a full field represented by one ambient
polynomial. The arbitrary test is smooth, not a finite element. -/
theorem smoothMatchedPair_eq_global_polynomial_test
    (G : PhysicalFrameGeometry d) (u : G.Fields k)
    (P : totalDegreeSpace d k) (hP : ∀ s : G.Cell, (u.val s).val = P.val)
    (φ : TestFunction G.frame ℝ ⊤) :
    smoothMatchedPair (φ : E d → ℝ) u =
      ∫ x : E d, inner ℝ (gradient P.val x) (gradient (φ : E d → ℝ) x) := by
  let f : E d → ℝ := fun x =>
    inner ℝ (gradient P.val x) (gradient (φ : E d → ℝ) x)
  have hφ : Continuous (gradient (φ : E d → ℝ)) := by
    have hdφ : ContDiff ℝ 1 (φ : E d → ℝ) := φ.contDiff.of_le (by simp)
    exact (InnerProductSpace.toDual ℝ (E d)).symm.continuous.comp
      (hdφ.continuous_fderiv (by norm_num))
  have hf : Continuous f := (polynomialGradient_continuous P.property).inner hφ
  have hcompact : IsCompact (⋃ s : G.Cell, G.cells s) :=
    isCompact_iUnion (simplicialTopCellHull_isCompact G.frameMesh.complex)
  have hint : IntegrableOn f (⋃ s : G.Cell, G.cells s) :=
    hf.continuousOn.integrableOn_compact hcompact
  calc
    smoothMatchedPair (φ : E d → ℝ) u = ∑ s : G.Cell, ∫ x in G.cells s, f x := by
      unfold smoothMatchedPair
      apply Finset.sum_congr rfl
      intro s hs
      rw [hP s]
      apply integral_congr_ae
      filter_upwards [] with x
      exact real_inner_comm _ _
    _ = ∫ x in ⋃ s : G.Cell, G.cells s, f x := by
      rw [integral_iUnion_ae
        (fun s => (simplicialTopCellHull_isCompact G.frameMesh.complex s).isClosed.measurableSet.nullMeasurableSet)
        (boundaryFittedTopCells_aeDisjoint G.frameMesh) hint, tsum_fintype]
    _ = ∫ x : E d, f x := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hnot : x ∉ tsupport (φ : E d → ℝ) := by
        intro hs
        exact hx (simplicialTopCellHull_cover G.frame G.frameMesh.complex
          G.frameMesh.finite_faces G.frameMesh.carrier_eq (φ.tsupport_subset hs))
      simp only [f, gradient, fderiv_of_notMem_tsupport ℝ hnot,
        map_zero, inner_zero_right]

/-- Exact kernel characterization on the complete matched field space.
It contains all constants and all relative child modes; no trace quotient
or selected stationary subspace is used in the statement. -/
theorem frame_allSmoothTests_iff_globalHarmonic
    (hd : 2 ≤ d) (G : PhysicalFrameGeometry d) (u : G.Fields k) :
    (∀ φ : TestFunction G.frame ℝ ⊤,
      smoothMatchedPair (φ : E d → ℝ) u = 0) ↔
    ∃ P : totalDegreeSpace d k, polynomialLaplacian P.val = 0 ∧
      ∀ s : G.Cell, (u.val s).val = P.val := by
  constructor
  · exact frame_globalHarmonic_of_all_smooth_tests hd G u
  · rintro ⟨P, hLap, hP⟩ φ
    rw [smoothMatchedPair_eq_global_polynomial_test G u P hP φ]
    exact weaklyHarmonic_of_basisLaplacian_eq_zero _ P.property G.frame hLap φ

end RitzPk.Completion
