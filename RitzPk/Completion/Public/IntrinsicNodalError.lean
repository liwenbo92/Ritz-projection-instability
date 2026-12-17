import RitzPk.Completion.Public.IntrinsicNodalGluing

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Public.IntrinsicNodal
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open RitzMain.Geometry.AffineInterpolation Set Metric MeasureTheory Filter
open scoped Classical BigOperators NNReal ENNReal Distributions Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

theorem vertex_distance (M : MappedMesh Ω) (i : Fin M.n) (ha : M.WholeMapAffine i)
    {x : E d} (hx : x ∈ (M.T i).cell) (j : Fin (d+1)) :
    ‖AvailableHost.physicalBasis M i ha j-x‖ ≤ Metric.diam (M.T i).cell := by
  have hv : AvailableHost.physicalBasis M i ha j ∈ (M.T i).cell := by
    rw [← AvailableHost.physicalBasis_hull M i ha]
    exact subset_convexHull ℝ _ (mem_range_self j)
  simpa only [dist_eq_norm] using
    Metric.dist_le_diam_of_mem (M.T i).compactCell.isBounded hv hx

theorem cell_value_error (M : MappedMesh Ω) (i : Fin M.n) (ha : M.WholeMapAffine i)
    {f : E d → ℝ} (hf : Differentiable ℝ f) {C : ℝ≥0}
    (hC : LipschitzWith C (fderiv ℝ f)) {H : ℝ} (hH : 0 ≤ H)
    (hdiam : Metric.diam (M.T i).cell ≤ H) {x : E d} (hx : x ∈ (M.T i).cell) :
    ‖piece M f i x-f x‖ ≤ (C : ℝ)*H^2 := by
  rw [piece_of_affine M f i ha]
  apply nodal_error_le_quadratic (S := univ)
    (convex_univ : Convex ℝ (univ : Set (E d))) (fun y _ => hf y)
    hC.lipschitzOnWith (AvailableHost.physicalBasis M i ha) (fun _ => mem_univ _)
    (by change x ∈ affineBasisHull _; rwa [AvailableHost.physicalBasis_hull]) hH
  exact fun j => (vertex_distance M i ha hx j).trans hdiam

/-- The physical shape ratio controls the derivative of the genuine
physical nodal polynomial, with no supplied-chart condition number. -/
theorem cell_derivative_error (M : MappedMesh Ω) (i : Fin M.n)
    (ha : M.WholeMapAffine i) {Γ : ℝ≥0} (hshape : M.ShapeBound Γ)
    {f : E d → ℝ} (hf : Differentiable ℝ f) {C : ℝ≥0}
    (hC : LipschitzWith C (fderiv ℝ f)) {H : ℝ}
    (hdiam : Metric.diam (M.T i).cell ≤ H) {x : E d} (hx : x ∈ (M.T i).cell) :
    ‖fderiv ℝ (piece M f i) x-fderiv ℝ f x‖ ≤
      ((d+1 : ℕ) : ℝ)*(Γ : ℝ)*(C : ℝ)*H := by
  let b := AvailableHost.physicalBasis M i ha
  have hb : convexHull ℝ (range b) = (M.T i).cell :=
    AvailableHost.physicalBasis_hull M i ha
  have hs := hshape i
  have hcoord : (∑ j, ‖coordDerivative b j‖)*Metric.diam (M.T i).cell ≤
      ((d+1 : ℕ) : ℝ)*(Γ : ℝ) := by
    have h := sum_coordDerivative_mul_diam_le_of_shape b (Γ := (Γ : ℝ))
      (by rw [hb]; exact hs.1) (by rw [hb]; exact hs.2)
    simpa only [hb,Fintype.card_fin] using h
  have he := nodal_fderiv_error_le_linear_scale (S := univ)
    (convex_univ : Convex ℝ (univ : Set (E d))) (fun y _ => hf y)
    hC.lipschitzOnWith b (fun _ => mem_univ _) (by rwa [hb])
    Metric.diam_nonneg (vertex_distance M i ha hx) hcoord
  rw [piece_of_affine M f i ha]
  exact he.trans (mul_le_mul_of_nonneg_left hdiam (by positivity))

theorem interpolant_error_global
    (M : MappedMesh Ω) (hface : M.FaceToFace)
    {f : E d → ℝ} (hf : Differentiable ℝ f) {C Γ H : ℝ≥0}
    (hC : LipschitzWith C (fderiv ℝ f)) (hshape : M.ShapeBound Γ)
    (hdiam : ∀ i, Metric.diam (M.T i).cell ≤ (H : ℝ))
    (K : Set (E d)) (hKΩ : K ⊆ (Ω : Set (E d))) (hfK : tsupport f ⊆ K)
    (hnear : ∀ i : Fin M.n, (M.T i).cell ∩ K ≠ ∅ → M.WholeMapAffine i)
    (hstar : ∀ (i : Fin M.n) (ha : M.WholeMapAffine i) (j : Fin (d+1)),
      f (AvailableHost.physicalBasis M i ha j) ≠ 0 → (M.T i).cell ⊆ K) :
    LipschitzWith (((d+1 : ℕ) : ℝ≥0)*Γ*C*H) (interpolant M f-f) ∧
      ∀ x, ‖interpolant M f x-f x‖ ≤ (C : ℝ)*(H : ℝ)^2 := by
  let err := interpolant M f-f
  let L : ℝ≥0 := ((d+1 : ℕ) : ℝ≥0)*Γ*C*H
  let cells : Option (Fin M.n) → Set (E d)
    | none => (Ω : Set (E d))ᶜ
    | some i => (M.T i).cell
  have hz : EqOn err 0 (Ω : Set (E d))ᶜ := by
    intro x hx
    have hxK : x ∉ K := fun h => hx (hKΩ h)
    have hI := interpolant_zero_outside M f K hstar hxK
    have hf₀ : f x=0 := image_eq_zero_of_notMem_tsupport (fun h => hxK (hfK h))
    simp only [err,Pi.sub_apply,hI,hf₀,sub_self,Pi.zero_apply]
  have hnonaffine (i : Fin M.n) (ha : ¬ M.WholeMapAffine i) :
      EqOn err 0 (M.T i).cell := by
    intro x hx
    have hxK := nonaffine_avoids M K hnear i ha hx
    have hI := interpolant_zero_outside M f K hstar hxK
    have hf₀ : f x=0 := image_eq_zero_of_notMem_tsupport (fun h => hxK (hfK h))
    simp only [err,Pi.sub_apply,hI,hf₀,sub_self,Pi.zero_apply]
  have hclosed : ∀ i, IsClosed (cells i) := by
    intro i
    cases i with
    | none => exact Ω.isOpen.isClosed_compl
    | some i => exact (M.T i).compactCell.isClosed
  have hcover : (univ : Set (E d)) ⊆ ⋃ i, cells i := by
    intro x _
    by_cases hx : x ∈ (Ω : Set (E d))
    · obtain ⟨i,hi⟩ := IntrinsicHost.cell_through_point M hx
      exact mem_iUnion.mpr ⟨some i,hi⟩
    · exact mem_iUnion.mpr ⟨none,hx⟩
  have hcont : Continuous err :=
    (interpolant_continuous M f K hnear hstar hface hKΩ).sub hf.continuous
  have hderiv : ∀ i x, x ∈ cells i → ∃ A : E d →L[ℝ] ℝ,
      HasFDerivWithinAt err A (cells i) x ∧ ‖A‖ ≤ (L : ℝ) := by
    intro i x hx
    cases i with
    | none =>
      refine ⟨0,?_,by simpa only [norm_zero] using L.coe_nonneg⟩
      apply (hasFDerivWithinAt_const (0 : ℝ) x (Ω : Set (E d))ᶜ).congr' _ hx
      exact fun y hy => hz hy
    | some i =>
      by_cases ha : M.WholeMapAffine i
      · let p := piece M f i
        have hp : HasFDerivAt p (fderiv ℝ p x) x := by
          change HasFDerivAt (piece M f i) (fderiv ℝ (piece M f i) x) x
          rw [piece_of_affine M f i ha]
          exact (nodal_hasFDerivAt (AvailableHost.physicalBasis M i ha)
            (f ∘ AvailableHost.physicalBasis M i ha) x).differentiableAt.hasFDerivAt
        refine ⟨fderiv ℝ p x-fderiv ℝ f x,?_,?_⟩
        · apply ((hp.sub (hf x).hasFDerivAt).hasFDerivWithinAt
            (s := (M.T i).cell)).congr' _ hx
          intro y hy
          change interpolant M f y-f y=p y-f y
          rw [interpolant_on_cell M f K hnear hstar hface i hy]
        · have h := cell_derivative_error M i ha hshape hf hC (hdiam i) hx
          simpa [L,p] using h
      · refine ⟨0,?_,by simpa only [norm_zero] using L.coe_nonneg⟩
        apply (hasFDerivWithinAt_const (0 : ℝ) x (M.T i).cell).congr' _ hx
        exact fun y hy => hnonaffine i ha hy
  constructor
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    exact dist_image_le_of_closed_piece_derivatives_on_segment cells err hclosed hcover
      hcont.continuousOn hderiv (subset_univ _)
  · intro x
    by_cases hx : x ∈ (Ω : Set (E d))
    · obtain ⟨i,hi⟩ := IntrinsicHost.cell_through_point M hx
      by_cases ha : M.WholeMapAffine i
      · rw [interpolant_on_cell M f K hnear hstar hface i hi]
        exact cell_value_error M i ha hf hC H.coe_nonneg (hdiam i) hi
      · have he : interpolant M f x-f x=0 := hnonaffine i ha hi
        rw [he,norm_zero]
        positivity
    · have he : interpolant M f x-f x=0 := hz hx
      rw [he,norm_zero]
      positivity

/-- A genuine approximant in the original full mapped P1 space, with
the actual H01 graph-norm error on the same open domain. -/
theorem H01_interpolation_error (M : MappedMesh Ω) (hface : M.FaceToFace)
    (φ : TestFunction Ω ℝ ⊤) {C Γ H : ℝ≥0}
    (hC : LipschitzWith C (fderiv ℝ (φ : E d → ℝ))) (hshape : M.ShapeBound Γ)
    (hdiam : ∀ i, Metric.diam (M.T i).cell ≤ (H : ℝ))
    (K : Set (E d)) (hK : IsCompact K) (hKΩ : K ⊆ (Ω : Set (E d)))
    (hφK : tsupport (φ : E d → ℝ) ⊆ K)
    (hnear : ∀ i : Fin M.n, (M.T i).cell ∩ K ≠ ∅ → M.WholeMapAffine i)
    (hstar : ∀ (i : Fin M.n) (ha : M.WholeMapAffine i) (j : Fin (d+1)),
      φ (AvailableHost.physicalBasis M i ha j) ≠ 0 → (M.T i).cell ⊆ K) :
    ∃ u : (M.pkStage 1).V, ‖H01_test Ω φ-(show H01 Ω from u.val)‖ ≤
      ((C : ℝ)*(H : ℝ)^2+((d+1 : ℕ) : ℝ)*(Γ : ℝ)*(C : ℝ)*(H : ℝ))*
        ‖compactIndicatorL2 K hK‖ := by
  obtain ⟨u,hu⟩ := exists_fullMappedP1_interpolant M (φ : E d → ℝ) K
    hnear hstar hface hK hKΩ
  let f := interpolant M (φ : E d → ℝ)-(φ : E d → ℝ)
  obtain ⟨hLip,hval⟩ := interpolant_error_global M hface
    (φ.contDiff.differentiable (by simp)) hC hshape hdiam K hKΩ hφK hnear hstar
  have hsupp : tsupport f ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra hxK
    have hI := interpolant_zero_outside M (φ : E d → ℝ) K hstar hxK
    have hφ : φ x=0 := image_eq_zero_of_notMem_tsupport (fun h => hxK (hφK h))
    exact hx (by simp only [f,Pi.sub_apply,hI,hφ,Pi.zero_apply,sub_self])
  have hs : HasCompactSupport f := hK.of_isClosed_subset isClosed_closure hsupp
  let w : H01 Ω := ⟨compactLipschitzGraph hLip hs,
    compactLipschitzGraph_mem_H01 hLip hs Ω (hsupp.trans hKΩ)⟩
  have hw : w=(show H01 Ω from u.val)-H01_test Ω φ := by
    apply H01_value_injective Ω
    rw [map_sub]
    apply Lp.ext
    have hwa : (H01_value Ω w : E d → ℝ) =ᵐ[volume] f :=
      MemLp.coeFn_toLp (hLip.continuous.memLp_of_hasCompactSupport hs)
    have hφa : (H01_value Ω (H01_test Ω φ) : E d → ℝ) =ᵐ[volume] (φ : E d → ℝ) :=
      testPairLinear_value_ae Ω φ
    filter_upwards [hwa,hu,hφa,
      Lp.coeFn_sub (H01_value Ω u.val) (H01_value Ω (H01_test Ω φ))]
      with x hx hux hφx hsub
    simp only [hsub,hx,hux,hφx,f,Pi.sub_apply]
  refine ⟨u,?_⟩
  rw [norm_sub_rev,← hw]
  have hn := compactLipschitzGraph_norm_le_fixed_support hLip hs K hK hsupp
    ((C : ℝ)*(H : ℝ)^2) (by positivity) hval
  simpa [w] using hn

end RitzPk.Completion.Public.IntrinsicNodal
