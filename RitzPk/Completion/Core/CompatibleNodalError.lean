import RitzPk.Completion.Core.CompatibleNodalAssembly
import RitzPk.Completion.Geometry.FixedChartTopology
import RitzPk.Completion.Public.IntrinsicNodalError

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.CompatibleNodal
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open RitzMain.Geometry.AffineInterpolation Set Metric MeasureTheory Filter
open scoped Classical BigOperators NNReal ENNReal Distributions Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

theorem physical_vertex_distance (M : MappedMesh Ω) (i : Fin M.n)
    {x : E d} (hx : x ∈ (M.T i).cell) (a : Fin (d+1)) :
    dist (physicalVertex M i a) x ≤ diam (M.T i).cell :=
  dist_le_diam_of_mem (M.T i).compactCell.isBounded (physicalVertex_mem M i a) hx

/-- No smoothness or chart normalization is needed for this value bound. -/
theorem piece_value_error (M : MappedMesh Ω) (i : Fin M.n)
    {f : E d → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f)
    {x : E d} (hx : x ∈ (M.T i).cell) :
    ‖piece M f i x-f x‖ ≤ (L : ℝ)*diam (M.T i).cell := by
  let b := referenceBasis M i
  have he : referencePiece M f i - AffineMap.const ℝ (E d) (f x) =
      nodal b (fun a => f (physicalVertex M i a)-f x) := by
    apply nodal_unique
    intro a
    simp only [AffineMap.coe_sub,Pi.sub_apply,AffineMap.const_apply,
      referencePiece_vertex]
    change referencePiece M f i (M.vertices i a) - _ = _
    rw [referencePiece_vertex]
  have hi : (M.T i).inverse x ∈ convexHull ℝ (range b) := by
    rw [referenceBasis_hull]
    exact (M.T i).mapsInverse hx
  change ‖(referencePiece M f i-AffineMap.const ℝ (E d) (f x))
    ((M.T i).inverse x)‖ ≤ _
  rw [he]
  apply nodal_norm_le b _ hi
  intro a
  rw [← dist_eq_norm]
  exact (hf.dist_le_mul _ _).trans
    (mul_le_mul_of_nonneg_left (physical_vertex_distance M i hx a) L.coe_nonneg)

/-- A fixed reference inradius bounds all actual barycentric derivatives. -/
theorem reference_coord_sum_le (M : MappedMesh Ω) (i : Fin M.n)
    {r : ℝ} (hr : 0 < r) (hball : r ≤ physicalInradius (M.T i).refCell) :
    (∑ a, ‖coordDerivative (referenceBasis M i) a‖) ≤ ((d+1 : ℕ) : ℝ)/r := by
  apply (le_div_iff₀ hr).mpr
  rw [Finset.sum_mul]
  calc
    ∑ a, ‖coordDerivative (referenceBasis M i) a‖*r ≤ ∑ _a : Fin (d+1), (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro a _
      have h := coordDerivative_mul_physicalInradius_le_one (referenceBasis M i) a
      rw [referenceBasis_hull] at h
      exact (mul_le_mul_of_nonneg_left hball (norm_nonneg _)).trans h
    _ = ((d+1 : ℕ) : ℝ) := by simp

/-- Subtracting one physical nodal value removes the constant part before
the reference derivative is bounded. The right side has one physical h. -/
theorem reference_derivative_le (M : MappedMesh Ω) (i : Fin M.n)
    {f : E d → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f)
    {r : ℝ} (hr : 0 < r) (hball : r ≤ physicalInradius (M.T i).refCell) :
    ‖nodalDerivative (referenceBasis M i) (f ∘ physicalVertex M i)‖ ≤
      (((d+1 : ℕ) : ℝ)/r)*(L : ℝ)*diam (M.T i).cell := by
  let a₀ : Fin (d+1) := ⟨0,Nat.zero_lt_succ d⟩
  let b := referenceBasis M i
  let g := f ∘ (M.T i).forward
  have he : nodalDerivative b (f ∘ physicalVertex M i) =
      nodalDerivative b (fun a => f (physicalVertex M i a)-f (physicalVertex M i a₀)) := by
    simpa only [g,Function.comp_apply,ContinuousLinearMap.zero_apply,sub_zero,
      physicalVertex,b,referenceBasis] using! nodalDerivative_sub_firstOrder b g (b a₀) 0
  rw [he]
  calc
    _ ≤ ∑ a, ‖coordDerivative b a‖*
        ‖f (physicalVertex M i a)-f (physicalVertex M i a₀)‖ :=
      nodalDerivative_norm_le _ _
    _ ≤ ∑ a, ‖coordDerivative b a‖*((L : ℝ)*diam (M.T i).cell) := by
      apply Finset.sum_le_sum
      intro a _
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      rw [← dist_eq_norm]
      exact (hf.dist_le_mul _ _).trans
        (mul_le_mul_of_nonneg_left (physical_vertex_distance M i
          (physicalVertex_mem M i a₀) a) L.coe_nonneg)
    _ = (∑ a, ‖coordDerivative b a‖)*((L : ℝ)*diam (M.T i).cell) := by
      rw [Finset.sum_mul]
    _ ≤ (((d+1 : ℕ) : ℝ)/r)*((L : ℝ)*diam (M.T i).cell) :=
      mul_le_mul_of_nonneg_right (reference_coord_sum_le M i hr hball) (by positivity)
    _ = _ := by ring

theorem ae_cell_interior (R : FixedRealization Ω) (i : Fin R.mesh.n) :
    ∀ᵐ x ∂volume.restrict (R.mesh.T i).cell, x ∈ interior (R.mesh.T i).cell := by
  apply (ae_restrict_iff' (R.mesh.T i).compactCell.measurableSet).mpr
  filter_upwards [Geometry.FixedChart.cell_interior_ae_eq R i] with x hx hcell
  exact Eq.mpr hx hcell

theorem ae_inverse_differentiable (R : FixedRealization Ω) (i : Fin R.mesh.n) :
    ∀ᵐ x ∂volume.restrict (R.mesh.T i).cell,
      DifferentiableAt ℝ (R.mesh.T i).inverse x := by
  filter_upwards [(inverse_lipschitzOn R i).ae_differentiableWithinAt
    (R.mesh.T i).compactCell.measurableSet,ae_cell_interior R i] with x hd hx
  exact hd.differentiableAt (mem_interior_iff_mem_nhds.mp hx)

/-- The gradient-relevant derivative of the literal assembled field,
including the original inverse derivative on exceptional curved cells. -/
theorem ae_interpolant_fderiv (R : FixedRealization Ω) (f : E d → ℝ)
    (i : Fin R.mesh.n) : ∀ᵐ x ∂volume.restrict (R.mesh.T i).cell,
      fderiv ℝ (interpolant R.mesh f) x =
        (nodalDerivative (referenceBasis R.mesh i) (f ∘ physicalVertex R.mesh i)).comp
          (fderiv ℝ (R.mesh.T i).inverse x) := by
  filter_upwards [ae_inverse_differentiable R i,ae_cell_interior R i] with x hd hx
  have hloc : interpolant R.mesh f =ᶠ[𝓝 x] piece R.mesh f i :=
    Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp hx)
      (fun y hy => interpolant_on_cell R f i hy)
  rw [hloc.fderiv_eq]
  exact ((nodal_hasFDerivAt (referenceBasis R.mesh i)
    (f ∘ physicalVertex R.mesh i) ((R.mesh.T i).inverse x)).comp x hd.hasFDerivAt).fderiv

theorem ae_interpolant_gradient_error_weighted (R : FixedRealization Ω)
    (i : Fin R.mesh.n) {f : E d → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f)
    {r : ℝ} (hr : 0 < r) (hball : r ≤ physicalInradius (R.mesh.T i).refCell) :
    ∀ᵐ x ∂volume.restrict (R.mesh.T i).cell,
      ‖gradient (interpolant R.mesh f) x-gradient f x‖^2 ≤
        (2*(L : ℝ)^2*(1+(((d+1 : ℕ) : ℝ)/r)^2))*
          (1+(diam (R.mesh.T i).cell)^2*‖fderiv ℝ (R.mesh.T i).inverse x‖^2) := by
  filter_upwards [ae_interpolant_fderiv R f i] with x hx
  let S : ℝ := ((d+1 : ℕ) : ℝ)/r
  let h : ℝ := diam (R.mesh.T i).cell
  let D : ℝ := ‖fderiv ℝ (R.mesh.T i).inverse x‖
  have hS : 0 ≤ S := by positivity
  have hh : 0 ≤ h := diam_nonneg
  have hD : 0 ≤ D := norm_nonneg _
  have hI : ‖fderiv ℝ (interpolant R.mesh f) x‖ ≤ S*(L : ℝ)*h*D := by
    rw [hx]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (reference_derivative_le R.mesh i hf hr hball) hD)
  have hdiff : ‖gradient (interpolant R.mesh f) x-gradient f x‖ ≤
      S*(L : ℝ)*h*D+(L : ℝ) := by
    calc
      _ = ‖fderiv ℝ (interpolant R.mesh f) x-fderiv ℝ f x‖ := by
        simp only [gradient,← map_sub,LinearIsometryEquiv.norm_map]
      _ ≤ ‖fderiv ℝ (interpolant R.mesh f) x‖+‖fderiv ℝ f x‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add hI (norm_fderiv_le_of_lipschitz ℝ hf)
  have hsquare := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hdiff
  have htwo : (S*(L : ℝ)*h*D+(L : ℝ))^2 ≤
      2*(S*(L : ℝ)*h*D)^2+2*(L : ℝ)^2 := by nlinarith [sq_nonneg (S*(L : ℝ)*h*D-(L : ℝ))]
  have hlast : 2*(S*(L : ℝ)*h*D)^2+2*(L : ℝ)^2 ≤
      (2*(L : ℝ)^2*(1+S^2))*(1+h^2*D^2) := by
    nlinarith [sq_nonneg S,sq_nonneg (L : ℝ),sq_nonneg (h*D),
      mul_nonneg (sq_nonneg (L : ℝ)) (sq_nonneg S),
      mul_nonneg (sq_nonneg (L : ℝ)) (sq_nonneg (h*D))]
  exact hsquare.trans (htwo.trans hlast)

/-- On an affine cell the actual reference construction equals physical
nodal interpolation; equality is proved before using physical shape. -/
theorem piece_eq_physical (M : MappedMesh Ω) (f : E d → ℝ)
    (i : Fin M.n) (ha : M.WholeMapAffine i) :
    EqOn (piece M f i) (Public.IntrinsicNodal.piece M f i) (M.T i).cell := by
  let e := Public.AvailableHost.chartEquiv M i ha
  let p := Public.IntrinsicNodal.piece M f i
  have he : p.comp e.toAffineMap = referencePiece M f i := by
    apply nodal_unique (referenceBasis M i) (f ∘ physicalVertex M i)
    intro a
    change p (e (M.vertices i a)) = f (physicalVertex M i a)
    unfold p
    rw [Public.IntrinsicNodal.piece_of_affine M f i ha]
    change nodal (Public.AvailableHost.physicalBasis M i ha)
      (f ∘ Public.AvailableHost.physicalBasis M i ha)
      (Public.AvailableHost.physicalBasis M i ha a) = _
    rw [nodal_vertex,Function.comp_apply,Public.AvailableHost.physicalBasis_vertex]
    rfl
  intro x hx
  change referencePiece M f i ((M.T i).inverse x) = p x
  rw [← he,AffineMap.comp_apply]
  change p (Public.AvailableHost.chartEquiv M i ha ((M.T i).inverse x)) = p x
  rw [← Public.AvailableHost.chartEquiv_forward M i ha ((M.T i).mapsInverse hx),
    (M.T i).rightInverse hx]

theorem ae_interpolant_gradient_error_affine (R : FixedRealization Ω)
    (i : Fin R.mesh.n) (ha : R.mesh.WholeMapAffine i)
    {Γ : ℝ≥0} (hshape : R.mesh.ShapeBound Γ) {f : E d → ℝ}
    (hf : Differentiable ℝ f) {C : ℝ≥0} (hC : LipschitzWith C (fderiv ℝ f))
    {H : ℝ} (hdiam : diam (R.mesh.T i).cell ≤ H) :
    ∀ᵐ x ∂volume.restrict (R.mesh.T i).cell,
      ‖gradient (interpolant R.mesh f) x-gradient f x‖ ≤
        ((d+1 : ℕ) : ℝ)*(Γ : ℝ)*(C : ℝ)*H := by
  filter_upwards [ae_cell_interior R i] with x hx
  have hloc : interpolant R.mesh f =ᶠ[𝓝 x] Public.IntrinsicNodal.piece R.mesh f i :=
    Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp hx) (fun y hy =>
      (interpolant_on_cell R f i hy).trans (piece_eq_physical R.mesh f i ha hy))
  have h := Public.IntrinsicNodal.cell_derivative_error R.mesh i ha hshape hf hC hdiam
    (interior_subset hx)
  simpa only [gradient,← map_sub,LinearIsometryEquiv.norm_map,hloc.fderiv_eq] using h

end RitzPk.Completion.CompatibleNodal
