import RitzPk.Completion.Core.TestApproximation
import RitzPk.Polynomial.SemanticExamples
import RitzMain.Realization.PhysicalNodalGluing
import RitzMain.Realization.InradiusBarycentricDerivative
import RitzMain.Realization.FiniteClosedPieceSegmentBound

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open RitzMain.Geometry.AffineInterpolation Set MeasureTheory Metric Filter
open scoped BigOperators NNReal ENNReal Distributions Topology

variable {d : ℕ}

/-- Every literal cell diameter is below the mesh supremum, including
meshes for which no nonempty-domain hypothesis has been supplied. -/
theorem affine_cell_diameter_le_maximum
    {D : TopologicalSpace.Opens (E d)} (M : BoundaryFittedMesh D)
    (s : simplicialTopCells M.complex) :
    diam (simplicialTopCellHull M.complex s) ≤ M.maxDiameter :=
  le_csSup M.diameterValues_finite.bddAbove (mem_range_self s)

/-- The active star of a nodal datum is contained in the fixed closed
thickening of its actual support.  No boundary-cell exemption is made. -/
theorem affine_active_cell_subset_cthickening
    {D : TopologicalSpace.Opens (E d)} (M : BoundaryFittedMesh D)
    (f : E d → ℝ) {δ : ℝ} (hmax : M.maxDiameter ≤ δ)
    (s : simplicialTopCells M.complex) (z : E d)
    (hz : z ∈ s.val) (hfz : f z ≠ 0) :
    simplicialTopCellHull M.complex s ⊆ cthickening δ (tsupport f) := by
  intro x hx
  apply mem_cthickening_of_dist_le x z δ (tsupport f) (subset_closure hfz)
  exact (Metric.dist_le_diam_of_mem (simplicialTopCellHull_isBounded M.complex s)
    hx (subset_convexHull ℝ _ hz)).trans
      ((affine_cell_diameter_le_maximum M s).trans hmax)

/-- One support enlargement is fixed before any stage index.  Its
compactness is independent of boundedness of the ambient domain. -/
theorem compact_test_support_enlargement
    (Ω : TopologicalSpace.Opens (E d)) (φ : TestFunction Ω ℝ ⊤) :
    ∃ δ : ℝ, 0 < δ ∧ IsCompact (cthickening δ (tsupport (φ : E d → ℝ))) ∧
      cthickening δ (tsupport (φ : E d → ℝ)) ⊆ (Ω : Set (E d)) := by
  obtain ⟨a, ha, hin⟩ := φ.hasCompactSupport.isCompact.exists_cthickening_subset_open
    Ω.isOpen φ.tsupport_subset
  obtain ⟨b, hb, hcompact⟩ := φ.hasCompactSupport.isCompact.exists_isCompact_cthickening
  refine ⟨min a b, lt_min ha hb, ?_, ?_⟩
  · exact hcompact.of_isClosed_subset isClosed_cthickening
      (cthickening_mono (min_le_right _ _) _)
  · exact (cthickening_mono (min_le_left _ _) _).trans hin

/-- The full affine P1 space is literally included in the full degree-k
space.  This inclusion is used only for approximation, not as an
instability argument. -/
theorem simplicialFullP1_le_fullPk
    (D : TopologicalSpace.Opens (E d)) (k : ℕ) (hk : 1 ≤ k)
    (R : _root_.Geometry.SimplicialComplex ℝ (E d)) :
    simplicialFullP1 D R ≤ simplicialFullPk D k R := by
  intro u hu
  apply (mem_simplicialFullPk_iff D k R u).mpr
  intro s hs hcard
  obtain ⟨a, ha⟩ := (mem_simplicialFullP1_iff D R u).mp hu s hs hcard
  obtain ⟨c, hc⟩ := totalDegreeSpace_mono hk (affineMap_mem_totalDegree_one a)
  refine ⟨c, ?_⟩
  change evalPolynomial c = (a : E d → ℝ) at hc
  rw [hc]; exact ha

theorem physical_nodal_basis_hull
    (R : _root_.Geometry.SimplicialComplex ℝ (E d)) (s : simplicialTopCells R) :
    convexHull ℝ (range (physicalTopCellBasis R s)) = simplicialTopCellHull R s :=
  congrArg (convexHull ℝ) (range_physicalTopCellBasis R s)

theorem physical_nodal_vertex_distance
    (R : _root_.Geometry.SimplicialComplex ℝ (E d)) (s : simplicialTopCells R)
    {x : E d} (hx : x ∈ simplicialTopCellHull R s) (i : Fin (d+1)) :
    ‖physicalTopCellBasis R s i-x‖ ≤ diam (simplicialTopCellHull R s) := by
  have hv : physicalTopCellBasis R s i ∈ simplicialTopCellHull R s := by
    rw [← physical_nodal_basis_hull]
    exact subset_convexHull ℝ _ (mem_range_self i)
  simpa only [dist_eq_norm] using
    Metric.dist_le_diam_of_mem (simplicialTopCellHull_isBounded R s) hv hx

/-- The pointwise value error uses the actual affine basis of a full
physical simplex; it has no global convex-carrier premise. -/
theorem physical_nodal_cell_value_error
    (R : _root_.Geometry.SimplicialComplex ℝ (E d)) (s : simplicialTopCells R)
    {f : E d → ℝ} (hf : Differentiable ℝ f) {C : ℝ≥0}
    (hC : LipschitzWith C (fderiv ℝ f)) {H : ℝ} (hH : 0 ≤ H)
    (hdiam : diam (simplicialTopCellHull R s) ≤ H)
    {x : E d} (hx : x ∈ simplicialTopCellHull R s) :
    ‖physicalCellNodalAffine R f s x-f x‖ ≤ (C : ℝ)*H^2 := by
  have hb : x ∈ convexHull ℝ (range (physicalTopCellBasis R s)) := by
    rwa [physical_nodal_basis_hull]
  exact nodal_error_le_quadratic (S := univ) (convex_univ : Convex ℝ (univ : Set (E d)))
    (fun y _ => hf y) hC.lipschitzOnWith (physicalTopCellBasis R s)
    (fun _ => mem_univ _) hb hH
    (fun i => (physical_nodal_vertex_distance R s hx i).trans hdiam)

/-- The derivative error is controlled by physical diameter/inradius.
The finite dimensional factor counts all d+1 barycentric coordinates. -/
theorem physical_nodal_cell_derivative_error
    {D : TopologicalSpace.Opens (E d)} (M : BoundaryFittedMesh D)
    (s : simplicialTopCells M.complex) {Γ : ℝ≥0} (hshape : M.ShapeBound Γ)
    {f : E d → ℝ} (hf : Differentiable ℝ f) {C : ℝ≥0}
    (hC : LipschitzWith C (fderiv ℝ f)) {H : ℝ}
    (hdiam : diam (simplicialTopCellHull M.complex s) ≤ H)
    {x : E d} (hx : x ∈ simplicialTopCellHull M.complex s) :
    ‖fderiv ℝ (physicalCellNodalAffine M.complex f s) x-fderiv ℝ f x‖ ≤
      ((d+1 : ℕ) : ℝ)*(Γ : ℝ)*(C : ℝ)*H := by
  let b := physicalTopCellBasis M.complex s
  let S := simplicialTopCellHull M.complex s
  have hb : convexHull ℝ (range b) = S := physical_nodal_basis_hull M.complex s
  have hs := hshape s
  have hcoord : (∑ i, ‖coordDerivative b i‖)*diam S ≤ ((d+1 : ℕ) : ℝ)*(Γ : ℝ) := by
    have h := sum_coordDerivative_mul_diam_le_of_shape b (Γ := (Γ : ℝ))
      (by rw [hb]; exact hs.1) (by rw [hb]; exact hs.2)
    simpa only [hb, Fintype.card_fin] using h
  have he := nodal_fderiv_error_le_linear_scale (S := univ)
    (convex_univ : Convex ℝ (univ : Set (E d))) (fun y _ => hf y)
    hC.lipschitzOnWith b (fun _ => mem_univ _) (by rwa [hb])
    Metric.diam_nonneg (physical_nodal_vertex_distance M.complex s hx) hcoord
  exact he.trans (mul_le_mul_of_nonneg_left hdiam (by positivity))

/-- Adding the closed exterior makes a finite closed cover of the whole
ambient Euclidean space.  Its error piece is identically zero. -/
theorem physical_nodal_error_global
    (D : TopologicalSpace.Opens (E d)) (M : BoundaryFittedMesh D)
    {f : E d → ℝ} (hf : Differentiable ℝ f) {C Γ H : ℝ≥0}
    (hC : LipschitzWith C (fderiv ℝ f)) (hshape : M.ShapeBound Γ)
    (hdiam : ∀ s : simplicialTopCells M.complex,
      diam (simplicialTopCellHull M.complex s) ≤ (H : ℝ))
    {K : Set (E d)} (hKD : K ⊆ (D : Set (E d)))
    (hfK : tsupport f ⊆ K)
    (hstar : ∀ (s : simplicialTopCells M.complex) (z : E d),
      z ∈ s.val → f z ≠ 0 → simplicialTopCellHull M.complex s ⊆ K) :
    LipschitzWith (((d+1 : ℕ) : ℝ≥0)*Γ*C*H)
      (physicalNodalInterpolant M.complex f-f) ∧
      ∀ x, ‖physicalNodalInterpolant M.complex f x-f x‖ ≤ (C : ℝ)*(H : ℝ)^2 := by
  classical
  letI : Fintype (simplicialTopCells M.complex) :=
    (simplicialTopCells_finite M.complex M.finite_faces).fintype
  let err := physicalNodalInterpolant M.complex f-f
  let L : ℝ≥0 := ((d+1 : ℕ) : ℝ≥0)*Γ*C*H
  let cells : Option (simplicialTopCells M.complex) → Set (E d)
    | none => (D : Set (E d))ᶜ
    | some s => simplicialTopCellHull M.complex s
  have hz : EqOn err 0 (D : Set (E d))ᶜ := by
    intro x hx
    have hxK : x ∉ K := fun h => hx (hKD h)
    have hI := physicalNodalInterpolant_zero_outside M.complex f K hstar hxK
    have hf₀ : f x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hxK (hfK h))
    simp only [err, Pi.sub_apply, hI, hf₀, sub_self, Pi.zero_apply]
  have hclosed : ∀ i, IsClosed (cells i) := by
    intro i
    cases i with
    | none => exact D.isOpen.isClosed_compl
    | some s => exact (simplicialTopCellHull_isCompact M.complex s).isClosed
  have hcover : (univ : Set (E d)) ⊆ ⋃ i, cells i := by
    intro x hx
    by_cases hxD : x ∈ (D : Set (E d))
    · obtain ⟨s, hs⟩ := mem_iUnion.mp
        (simplicialTopCellHull_cover D M.complex M.finite_faces M.carrier_eq hxD)
      exact mem_iUnion.mpr ⟨some s, hs⟩
    · exact mem_iUnion.mpr ⟨none, hxD⟩
  obtain ⟨CI, hI⟩ := physicalNodalInterpolant_lipschitz M.complex D M.finite_faces
    M.carrier_eq f hKD hstar
  have hcont : Continuous err := hI.continuous.sub hf.continuous
  have hderiv : ∀ i x, x ∈ cells i → ∃ A : E d →L[ℝ] ℝ,
      HasFDerivWithinAt err A (cells i) x ∧ ‖A‖ ≤ (L : ℝ) := by
    intro i x hx
    cases i with
    | none =>
      refine ⟨0, ?_, by simpa only [norm_zero] using L.coe_nonneg⟩
      apply (hasFDerivWithinAt_const (0 : ℝ) x (D : Set (E d))ᶜ).congr' _ hx
      exact fun y hy => hz hy
    | some s =>
      let p := physicalCellNodalAffine M.complex f s
      have hp : HasFDerivAt p (fderiv ℝ p x) x :=
        (nodal_hasFDerivAt (physicalTopCellBasis M.complex s)
          (f ∘ physicalTopCellBasis M.complex s) x).differentiableAt.hasFDerivAt
      refine ⟨fderiv ℝ p x-fderiv ℝ f x, ?_, ?_⟩
      · apply ((hp.sub (hf x).hasFDerivAt).hasFDerivWithinAt
          (s := simplicialTopCellHull M.complex s)).congr' _ hx
        intro y hy
        change physicalNodalInterpolant M.complex f y-f y = p y-f y
        rw [physicalNodalInterpolant_on_cell M.complex f s hy]
      · have h := physical_nodal_cell_derivative_error M s hshape hf hC (hdiam s) hx
        simpa [L] using h
  constructor
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    exact dist_image_le_of_closed_piece_derivatives_on_segment cells err hclosed hcover
      hcont.continuousOn hderiv (subset_univ _)
  · intro x
    by_cases hxD : x ∈ (D : Set (E d))
    · obtain ⟨s, hs⟩ := mem_iUnion.mp
        (simplicialTopCellHull_cover D M.complex M.finite_faces M.carrier_eq hxD)
      rw [physicalNodalInterpolant_on_cell M.complex f s hs]
      exact physical_nodal_cell_value_error M.complex s hf hC H.coe_nonneg (hdiam s) hs
    · have he : physicalNodalInterpolant M.complex f x-f x = 0 := hz hxD
      rw [he, norm_zero]
      positivity

/-- A fixed compact set supplies an ambient L2 majorant.  No finite
measure assumption is made on the whole ambient domain. -/
theorem compact_indicator_memLp (K : Set (E d)) (hK : IsCompact K) :
    MemLp (K.indicator (fun _ : E d => (1 : ℝ))) 2 volume := by
  apply (memLp_indicator_iff_restrict hK.isClosed.measurableSet).mpr
  letI : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hK.measure_lt_top⟩
  exact memLp_const 1

def compactIndicatorL2 (K : Set (E d)) (hK : IsCompact K) : FunctionL2 d :=
  (compact_indicator_memLp K hK).toLp (K.indicator (fun _ : E d => (1 : ℝ)))

theorem compactIndicatorL2_ae (K : Set (E d)) (hK : IsCompact K) :
    (compactIndicatorL2 K hK : E d → ℝ) =ᵐ[volume]
      K.indicator (fun _ : E d => (1 : ℝ)) :=
  MemLp.coeFn_toLp _

/-- A global Lipschitz error supported in one compact set has a graph
norm bound from its value bound and Lipschitz constant.  This controls
the actual value/weak-gradient L2 pair, with its inherited maximum norm. -/
theorem compactLipschitzGraph_norm_le_fixed_support
    {f : E d → ℝ} {C : ℝ≥0} (hf : LipschitzWith C f)
    (hs : HasCompactSupport f) (K : Set (E d)) (hK : IsCompact K)
    (hin : tsupport f ⊆ K) (a : ℝ) (ha : 0 ≤ a) (hval : ∀ x, ‖f x‖ ≤ a) :
    ‖compactLipschitzGraph hf hs‖ ≤ (a+(C : ℝ))*‖compactIndicatorL2 K hK‖ := by
  have hv : ‖(compactLipschitzGraph hf hs).1‖ ≤ a*‖compactIndicatorL2 K hK‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [MemLp.coeFn_toLp (hf.continuous.memLp_of_hasCompactSupport hs),
      compactIndicatorL2_ae K hK] with x hx hi
    change ‖(hf.continuous.memLp_of_hasCompactSupport hs).toLp f x‖ ≤ _
    rw [hx, hi]
    by_cases hxK : x ∈ K
    · simpa only [indicator_of_mem hxK, norm_one, mul_one] using hval x
    · have hz : f x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hxK (hin h))
      simp only [indicator_of_notMem hxK, hz, norm_zero, mul_zero, le_refl]
  have hg : ‖(compactLipschitzGraph hf hs).2‖ ≤ (C : ℝ)*‖compactIndicatorL2 K hK‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [MemLp.coeFn_toLp (RitzMain.Analysis.WeakGradient.compact_lipschitz_memLp_gradient hf hs 2),
      compactIndicatorL2_ae K hK] with x hx hi
    change ‖(RitzMain.Analysis.WeakGradient.compact_lipschitz_memLp_gradient hf hs 2).toLp
      (gradient f) x‖ ≤ _
    rw [hx, hi]
    by_cases hxK : x ∈ K
    · simp only [indicator_of_mem hxK, norm_one, mul_one]
      simpa only [gradient, LinearIsometryEquiv.norm_map] using
        norm_fderiv_le_of_lipschitz ℝ hf (x₀ := x)
    · have hnot : x ∉ tsupport f := fun h => hxK (hin h)
      simp only [indicator_of_notMem hxK, gradient,
        fderiv_of_notMem_tsupport ℝ hnot, map_zero, norm_zero, mul_zero, le_refl]
  rw [Prod.norm_def]
  apply max_le
  · exact hv.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right C.coe_nonneg)
      (norm_nonneg _))
  · exact hg.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ha) (norm_nonneg _))

/-- The actual interpolant is globally in H01 of the stage domain and
then included isometrically in the ambient H01 space.  The estimate is
on the genuine graph difference, not just on a chosen function. -/
theorem affine_nodal_H01_error
    (Ω D : TopologicalSpace.Opens (E d)) (hDΩ : D ≤ Ω)
    (M : BoundaryFittedMesh D) (k : ℕ) (hk : 1 ≤ k)
    (φ : TestFunction Ω ℝ ⊤) {C Γ H : ℝ≥0}
    (hC : LipschitzWith C (fderiv ℝ (φ : E d → ℝ)))
    (hshape : M.ShapeBound Γ)
    (hdiam : ∀ s : simplicialTopCells M.complex,
      diam (simplicialTopCellHull M.complex s) ≤ (H : ℝ))
    (K : Set (E d)) (hK : IsCompact K) (hKD : K ⊆ (D : Set (E d)))
    (hφK : tsupport (φ : E d → ℝ) ⊆ K)
    (hstar : ∀ (s : simplicialTopCells M.complex) (z : E d),
      z ∈ s.val → φ z ≠ 0 → simplicialTopCellHull M.complex s ⊆ K) :
    ∃ v : extendedTrial D Ω hDΩ (simplicialFullPk D k M.complex),
      ‖H01_test Ω φ-(v : H01 Ω)‖ ≤
        ((C : ℝ)*(H : ℝ)^2 + ((d+1 : ℕ) : ℝ)*(Γ : ℝ)*(C : ℝ)*(H : ℝ))*
          ‖compactIndicatorL2 K hK‖ := by
  obtain ⟨u, hu⟩ := exists_simplicialFullP1_nodalInterpolant M.complex D
    M.finite_faces M.carrier_eq (φ : E d → ℝ) hK hKD hstar
  have hPk : (u : H01 D) ∈ simplicialFullPk D k M.complex :=
    simplicialFullP1_le_fullPk D k hk M.complex u.property
  let v : extendedTrial D Ω hDΩ (simplicialFullPk D k M.complex) :=
    ⟨H01_inclusion hDΩ (u : H01 D), ⟨u, hPk, rfl⟩⟩
  let f := physicalNodalInterpolant M.complex (φ : E d → ℝ)-(φ : E d → ℝ)
  obtain ⟨hLip, hval⟩ := physical_nodal_error_global D M
    (φ.contDiff.differentiable (by simp)) hC hshape hdiam hKD hφK hstar
  have hsupp : tsupport f ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra hxK
    have hI := physicalNodalInterpolant_zero_outside M.complex (φ : E d → ℝ) K hstar hxK
    have hφ : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hxK (hφK h))
    exact hx (by simp only [f, Pi.sub_apply, Pi.zero_apply, hI, hφ, sub_self])
  have hs : HasCompactSupport f := hK.of_isClosed_subset isClosed_closure hsupp
  let w : H01 Ω :=
    ⟨compactLipschitzGraph hLip hs,
      compactLipschitzGraph_mem_H01 hLip hs Ω (hsupp.trans (hKD.trans hDΩ))⟩
  have hw : w = (v : H01 Ω)-H01_test Ω φ := by
    apply H01_value_injective Ω
    rw [map_sub]
    apply Lp.ext
    have hwa : (H01_value Ω w : E d → ℝ) =ᵐ[volume] f :=
      MemLp.coeFn_toLp (hLip.continuous.memLp_of_hasCompactSupport hs)
    have hva : (H01_value Ω (v : H01 Ω) : E d → ℝ) =ᵐ[volume]
        physicalNodalInterpolant M.complex (φ : E d → ℝ) := hu
    have hφa : (H01_value Ω (H01_test Ω φ) : E d → ℝ) =ᵐ[volume] (φ : E d → ℝ) :=
      testPairLinear_value_ae Ω φ
    filter_upwards [hwa, hva, hφa,
      Lp.coeFn_sub (H01_value Ω (v : H01 Ω)) (H01_value Ω (H01_test Ω φ))]
      with x hx hvx hφx hsub
    simp only [hsub, hx, hvx, hφx, f, Pi.sub_apply]
  refine ⟨v, ?_⟩
  rw [norm_sub_rev, ← hw]
  have hn := compactLipschitzGraph_norm_le_fixed_support hLip hs K hK hsupp
    ((C : ℝ)*(H : ℝ)^2) (by positivity) hval
  simpa [w] using hn

/-- A-COMPACT-TEST-INTERPOLATION from the accepted physical P1 nodal
construction, exact P1⊆Pk inclusion and the proved all-later error bound.
The signature matches the inherited producer without extra hypotheses.
The dimension hypothesis is retained for interface compatibility; the
local interpolation argument itself does not require d≥2. -/
theorem affine_compact_test_approximation_from_nodal
    (Ω : TopologicalSpace.Opens (E d)) (k : ℕ) (hk : 1 ≤ k) (hd : 2 ≤ d)
    (T : ℕ → PhysicalStage d k) (hinner : ∀ J, (T J).trial.D ≤ Ω)
    (haffine : ∀ J, (T J).IsAffine)
    (κ : ℝ) (hκ : 0 < κ) (hshape : ∀ J, (T J).ShapeBound κ)
    (hfine : Tendsto (fun J => (T J).maximum) atTop (𝓝 0))
    (hexhaust : ∀ K : Set (E d), IsCompact K → K ⊆ (Ω : Set (E d)) →
      ∀ᶠ J in atTop, K ⊆ ((T J).trial.D : Set (E d)))
    (φ : TestFunction Ω ℝ ⊤) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ J in atTop, ∃ v : (T J).ambientSpace Ω (hinner J),
      ‖H01_test Ω φ-(v : H01 Ω)‖ < ε := by
  obtain ⟨δ, hδ, hK, hKΩ⟩ := compact_test_support_enlargement Ω φ
  let K := cthickening δ (tsupport (φ : E d → ℝ))
  have hφK : tsupport (φ : E d → ℝ) ⊆ K := self_subset_cthickening _
  have htestOrder : ContDiff ℝ 2 (φ : E d → ℝ) := φ.contDiff.of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
  have hD : ContDiff ℝ 1 (fderiv ℝ (φ : E d → ℝ)) :=
    htestOrder.fderiv_right (by norm_num)
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    (φ.hasCompactSupport.fderiv ℝ) hD one_ne_zero
  let Γ : ℝ≥0 := ⟨κ, hκ.le⟩
  let H (J : ℕ) : ℝ≥0 := ⟨max (T J).maximum 0, le_max_right _ _⟩
  have hH : Tendsto (fun J => (H J : ℝ)) atTop (𝓝 0) := by
    simpa only [H, max_self] using! hfine.max
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  have herr : Tendsto (fun J =>
      ((C : ℝ)*(H J : ℝ)^2 + ((d+1 : ℕ) : ℝ)*κ*(C : ℝ)*(H J : ℝ))*
        ‖compactIndicatorL2 K hK‖) atTop (𝓝 0) := by
    have hv := (hH.pow 2).const_mul (C : ℝ)
    have hg := hH.const_mul (((d+1 : ℕ) : ℝ)*κ*(C : ℝ))
    simpa only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_add, zero_mul] using
      (hv.add hg).mul_const ‖compactIndicatorL2 K hK‖
  filter_upwards [hexhaust K hK hKΩ,
    hfine.eventually (gt_mem_nhds hδ), herr.eventually (gt_mem_nhds hε)]
    with J hKD hsmall herror
  have ha := haffine J
  have hin := hinner J
  have hsh := hshape J
  suffices ∀ h : (T J).trial.D ≤ Ω, ∃ v : (T J).ambientSpace Ω h,
      ‖H01_test Ω φ-(v : H01 Ω)‖ < ε from this (hinner J)
  cases hT : T J with
  | mapped D M => simp only [hT, PhysicalStage.IsAffine] at ha
  | affine D hbounded M =>
    intro h
    have hDΩ : D ≤ Ω := by
      simpa only [hT, PhysicalStage.trial, affineTrialStage] using hin
    have hKD' : K ⊆ (D : Set (E d)) := by
      simpa only [hT, PhysicalStage.trial, affineTrialStage] using hKD
    have hmax : M.maxDiameter ≤ δ := by
      simpa only [hT, PhysicalStage.maximum] using hsmall.le
    have hdiam : ∀ s : simplicialTopCells M.complex,
        diam (simplicialTopCellHull M.complex s) ≤ (H J : ℝ) := by
      intro s
      exact (affine_cell_diameter_le_maximum M s).trans
        (by simpa only [H, hT, PhysicalStage.maximum] using! le_max_left M.maxDiameter 0)
    have hstar : ∀ (s : simplicialTopCells M.complex) (z : E d),
        z ∈ s.val → φ z ≠ 0 → simplicialTopCellHull M.complex s ⊆ K :=
      affine_active_cell_subset_cthickening M (φ : E d → ℝ) hmax
    have hshape' : M.ShapeBound Γ := by
      simpa only [hT, PhysicalStage.ShapeBound, Γ] using! hsh
    obtain ⟨v, hv⟩ := affine_nodal_H01_error Ω D hDΩ M k hk φ hC
      hshape' hdiam K hK hKD' hφK hstar
    have hv' : ‖H01_test Ω φ-(v : H01 Ω)‖ < ε := hv.trans_lt herror
    change ∃ v : extendedTrial D Ω _ (simplicialFullPk D k M.complex),
      ‖H01_test Ω φ-(v : H01 Ω)‖ < ε
    exact ⟨v, hv'⟩

end RitzPk.Completion
