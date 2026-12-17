import RitzPk.Completion.Geometry.PersistentFixedRaw

/-!
# Derivative consistency on arbitrary shrinking raw fixed subdivisions

The index is the actual final-mesh index. A containing child is selected
only inside the pointwise proof. The interpolation itself retains the
actual complete mesh and all its nodal values. Uniform reference shape
and the original fixed chart constants give a bound independent of the
subdivision history. No canonical-grid containment is assumed.
-/
noncomputable section
set_option autoImplicit false
open scoped NNReal

namespace RitzPk.Completion.Geometry.PersistentFixed
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open RitzMain.Geometry.AffineInterpolation Set Metric MeasureTheory Filter
open CompatibleNodal
open scoped Classical BigOperators Topology

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}

theorem raw_vertex_values {R : FixedRealization D} (S : RawSubdivision R)
    (f : E d → ℝ) (a : Fin S.mesh.n) :
    f ∘ physicalVertex S.mesh a =
      (f ∘ (R.mesh.T (S.parent a)).forward) ∘ referenceBasis S.mesh a := by
  funext v
  change f ((S.mesh.T a).forward (S.mesh.vertices a v)) =
    f ((R.mesh.T (S.parent a)).forward (S.mesh.vertices a v))
  rw [S.forward_eq a]

theorem ae_interpolant_derivative (R : FixedRealization D)
    (S : ℕ → RawSubdivision R) (f : E d → ℝ) :
    ∀ᵐ x ∂volume, ∀ j : ℕ, ∀ a : Fin (S j).mesh.n,
      x ∈ ((S j).mesh.T a).cell →
        fderiv ℝ (interpolant (S j).mesh f) x =
          (nodalDerivative (referenceBasis (S j).mesh a)
            (f ∘ physicalVertex (S j).mesh a)).comp
              (fderiv ℝ ((S j).mesh.T a).inverse x) := by
  apply ae_all_iff.mpr
  intro j
  apply ae_all_iff.mpr
  intro a
  exact (ae_restrict_iff' ((S j).mesh.T a).compactCell.measurableSet).mp
    (ae_interpolant_fderiv (S j).realization f a)

/-- The original-chart tangent is tested on the actual child containing
the point. This argument works for every shrinking reference mesh with
one uniform reference shape bound, whether or not the meshes are nested. -/
theorem ae_derivative_tendsto_on_original_cell (R : FixedRealization D)
    (S : ℕ → RawSubdivision R) {κ : ℝ} (hκ : 0 < κ)
    (hshape : ∀ j a, 0 < physicalInradius ((S j).mesh.T a).refCell ∧
      diam ((S j).mesh.T a).refCell /
        physicalInradius ((S j).mesh.T a).refCell ≤ κ)
    (hfine : Tendsto (fun j => (S j).mesh.maxDiameter) atTop (𝓝 0))
    (f : E d → ℝ) (hf : Differentiable ℝ f) (i : Fin R.mesh.n) :
    ∀ᵐ x ∂volume.restrict (R.mesh.T i).cell,
      Tendsto (fun j => fderiv ℝ (interpolant (S j).mesh f) x)
        atTop (𝓝 (fderiv ℝ f x)) := by
  filter_upwards [FixedGrid.original_ae_derivative_data R i,
    (ae_interpolant_derivative R S f).filter_mono (ae_mono Measure.restrict_le_self),
    ae_containing_child R S i,
    ae_restrict_mem (R.mesh.T i).compactCell.measurableSet]
    with x hx hformula hcover hxcell
  obtain ⟨A, hA, hAinv, _hAnorm, _hAinvnorm⟩ := hx
  choose a hparent hcell using hcover
  let b (j : ℕ) := referenceBasis (S j).mesh (a j)
  let ξ := (R.mesh.T i).inverse x
  let g := f ∘ (R.mesh.T i).forward
  have hξ : ∀ j, ξ ∈ convexHull ℝ (range (b j)) := by
    intro j
    rw [referenceBasis_hull]
    have h := ((S j).mesh.T (a j)).mapsInverse (hcell j)
    simpa only [(S j).inverse_eq (a j), hparent j, ξ] using h
  have hvertex (j : ℕ) : f ∘ physicalVertex (S j).mesh (a j) = g ∘ b j := by
    simpa only [hparent j, g, b] using raw_vertex_values (S j) f (a j)
  have hg : HasFDerivAt g ((fderiv ℝ f x).comp A.toContinuousLinearMap) ξ := by
    have houter : HasFDerivAt f (fderiv ℝ f x) ((R.mesh.T i).forward ξ) := by
      simpa only [ξ, (R.mesh.T i).rightInverse hxcell] using (hf x).hasFDerivAt
    exact houter.comp ξ hA
  have hnodal := FixedNodal.nodalDerivative_tendsto_of_hasFDerivAt b hg hκ hξ
    (fun j => by rw [referenceBasis_hull]; exact (hshape j (a j)).1)
    (fun j => by rw [referenceBasis_hull]; exact (hshape j (a j)).2)
    (by simpa only [b, referenceBasis_hull] using reference_diameter_tendsto R S hfine a)
  have hcomp : Tendsto (fun j => (nodalDerivative (b j) (g ∘ b j)).comp
      A.symm.toContinuousLinearMap) atTop
      (𝓝 (((fderiv ℝ f x).comp A.toContinuousLinearMap).comp A.symm.toContinuousLinearMap)) :=
    ((continuous_id.clm_comp_const A.symm.toContinuousLinearMap).tendsto _).comp hnodal
  have he : ((fderiv ℝ f x).comp A.toContinuousLinearMap).comp
      A.symm.toContinuousLinearMap = fderiv ℝ f x := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      A.apply_symm_apply]
  rw [he] at hcomp
  convert hcomp using 1
  funext j
  rw [hformula j (a j) (hcell j), hvertex j, (S j).inverse_eq (a j),
    hparent j, hAinv.fderiv]

/-- The dominating derivative cap is computed from the original finite
realization and one reference shape constant. No accumulated history
constant, number of cells, or child inverse-normalization factor occurs. -/
theorem ae_interpolant_derivative_bound (R : FixedRealization D)
    (S : ℕ → RawSubdivision R) {κ : ℝ} (hκ : 0 < κ)
    (hshape : ∀ j a, 0 < physicalInradius ((S j).mesh.T a).refCell ∧
      diam ((S j).mesh.T a).refCell /
        physicalInradius ((S j).mesh.T a).refCell ≤ κ)
    (f : E d → ℝ) {L : ℝ≥0} (hf : LipschitzWith L f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂volume, ∀ j : ℕ,
      ∀ a : Fin (S j).mesh.n, x ∈ ((S j).mesh.T a).cell →
        ‖fderiv ℝ (interpolant (S j).mesh f) x‖ ≤ C := by
  let Lo := FixedChart.commonChartBound R
  have hLo : 0 < Lo := FixedChart.commonChartBound_pos R
  let C : ℝ := ((d+1 : ℕ) : ℝ)*κ*(L : ℝ)*Lo^2
  have hdata : ∀ᵐ x ∂volume, ∀ i : Fin R.mesh.n, x ∈ (R.mesh.T i).cell →
      ∃ A : E d ≃L[ℝ] E d,
        HasFDerivAt (R.mesh.T i).forward A.toContinuousLinearMap ((R.mesh.T i).inverse x) ∧
        HasFDerivAt (R.mesh.T i).inverse A.symm.toContinuousLinearMap x ∧
        ‖A.toContinuousLinearMap‖ ≤ R.chartBound i ∧
        ‖A.symm.toContinuousLinearMap‖ ≤ R.chartBound i := by
    apply ae_all_iff.mpr
    intro i
    exact (ae_restrict_iff' (R.mesh.T i).compactCell.measurableSet).mp
      (FixedGrid.original_ae_derivative_data R i)
  refine ⟨C, by positivity, ?_⟩
  filter_upwards [ae_interpolant_derivative R S f, hdata] with x hformula hx
  intro j a hcell
  let i := (S j).parent a
  have hxold : x ∈ (R.mesh.T i).cell := (S j).physical_subset a hcell
  obtain ⟨A, _hA, hAinv, _hAnorm, hAinvnorm⟩ := hx i hxold
  let b := referenceBasis (S j).mesh a
  let g := f ∘ (R.mesh.T i).forward
  have hg : LipschitzOnWith (L*⟨Lo, hLo.le⟩) g (convexHull ℝ (range b)) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro y hy z hz
    rw [referenceBasis_hull] at hy hz
    calc
      dist (g y) (g z) ≤ (L : ℝ)*dist ((R.mesh.T i).forward y)
          ((R.mesh.T i).forward z) := hf.dist_le_mul _ _
      _ ≤ (L : ℝ)*(Lo*dist y z) := mul_le_mul_of_nonneg_left
        ((FixedChart.common_biLipschitz R i).2 y ((S j).referenceInto a hy)
          z ((S j).referenceInto a hz)).2 L.coe_nonneg
      _ = ((L*⟨Lo, hLo.le⟩ : ℝ≥0) : ℝ)*dist y z := by
        rw [NNReal.coe_mul]
        exact (mul_assoc _ _ _).symm
  have hND : ‖nodalDerivative b (f ∘ physicalVertex (S j).mesh a)‖ ≤
      ((d+1 : ℕ) : ℝ)*κ*((L : ℝ)*Lo) := by
    have hv : f ∘ physicalVertex (S j).mesh a = g ∘ b := raw_vertex_values (S j) f a
    rw [hv]
    have h := FixedNodal.nodalDerivative_norm_le_of_lipschitzOn b hg (κ := κ)
      (by rw [referenceBasis_hull]; exact (hshape j a).1)
      (by rw [referenceBasis_hull]; exact (hshape j a).2)
    simpa only [NNReal.coe_mul] using! h
  rw [hformula j a hcell, (S j).inverse_eq a, hAinv.fderiv]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul hND (hAinvnorm.trans (FixedChart.chartBound_le_common R i))
      (norm_nonneg _) (by positivity)).trans_eq (by dsimp only [C]; ring))

end RitzPk.Completion.Geometry.PersistentFixed
