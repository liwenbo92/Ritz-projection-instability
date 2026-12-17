import RitzPk.Completion.Geometry.FixedGridInterpolation
import RitzPk.Completion.Geometry.HostDerivativeGate
import RitzPk.Completion.Core.FixedChartNodalConsistency

/-!
# Actual a.e. derivative consistency on fixed nonlinear charts

The original forward map and its true inverse are differentiable almost
everywhere with mutually inverse derivatives. Every point in an original
cell is covered by one of that cell's own raw dyadic subcells. Their
reference simplex diameters vanish with uniform shape. The actual
reference nodal derivative therefore converges by pointwise first-order
consistency, then composition with the same original inverse derivative
gives convergence of the physical interpolant derivative.

The cell choice used in this proof is pointwise. The interpolant and
the physical mesh family retain their original literal level indices.
No new derivative modulus or desired convergence premise is introduced.
-/
noncomputable section
set_option autoImplicit false
open scoped NNReal

namespace RitzPk.Completion.Geometry.FixedGrid
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open RitzMain.Geometry.AffineInterpolation Set Metric MeasureTheory Filter
open CompatibleNodal
open scoped Classical BigOperators Topology

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}

/-- The actual physical frontier is null by the original mesh geometry,
so the inverse-derivative data hold on the whole original closed cell. -/
theorem original_ae_derivative_data (R : FixedRealization D) (i : Fin R.mesh.n) :
    ∀ᵐ x ∂volume.restrict (R.mesh.T i).cell,
      ∃ A : E d ≃L[ℝ] E d,
        HasFDerivAt (R.mesh.T i).forward A.toContinuousLinearMap ((R.mesh.T i).inverse x) ∧
        HasFDerivAt (R.mesh.T i).inverse A.symm.toContinuousLinearMap x ∧
        ‖A.toContinuousLinearMap‖ ≤ R.chartBound i ∧
        ‖A.symm.toContinuousLinearMap‖ ≤ R.chartBound i := by
  rw [← Measure.restrict_congr_set (FixedChart.cell_interior_ae_eq R i)]
  apply Host.closedCell_ae_inverse_derivative_of_convex _ (R.chartBiLipschitz i)
  rw [R.mesh.refSimplex i]
  exact convex_convexHull ℝ _

/-- A countable intersection supplies the actual formula at every
literal dyadic level and every one of its finitely many cells. -/
theorem rawDyadic_ae_fderiv (R : FixedRealization D) (f : E d → ℝ) :
    ∀ᵐ x ∂volume, ∀ j : ℕ, ∀ a : Fin (rawDyadic R j).mesh.n,
      x ∈ ((rawDyadic R j).mesh.T a).cell →
        fderiv ℝ (interpolant (rawDyadic R j).mesh f) x =
          (nodalDerivative (referenceBasis (rawDyadic R j).mesh a)
            (f ∘ physicalVertex (rawDyadic R j).mesh a)).comp
              (fderiv ℝ ((rawDyadic R j).mesh.T a).inverse x) := by
  apply ae_all_iff.mpr
  intro j
  apply ae_all_iff.mpr
  intro a
  exact (ae_restrict_iff' ((rawDyadic R j).mesh.T a).compactCell.measurableSet).mp
    (ae_interpolant_fderiv (rawDyadic R j) f a)

/-- Convergence on one actual original physical cell, for a globally
differentiable test. The chart itself needs only its original fixed
closed-cell bi-Lipschitz assumptions. -/
theorem rawDyadic_ae_fderiv_tendsto_on_cell (hd : 0 < d) (R : FixedRealization D)
    (f : E d → ℝ) (hf : Differentiable ℝ f) (i : Fin R.mesh.n) :
    ∀ᵐ x ∂volume.restrict (R.mesh.T i).cell,
      Tendsto (fun j => fderiv ℝ (interpolant (rawDyadic R j).mesh f) x)
        atTop (𝓝 (fderiv ℝ f x)) := by
  obtain ⟨B,κ,hB,hκ,hbounds⟩ := raw_reference_bounds hd R
  filter_upwards [original_ae_derivative_data R i,
    (rawDyadic_ae_fderiv R f).filter_mono (ae_mono Measure.restrict_le_self),
    ae_restrict_mem (R.mesh.T i).compactCell.measurableSet] with x hx hformula hxcell
  obtain ⟨A,hA,hAinv,hAnorm,hAinvnorm⟩ := hx
  choose a hparent hcell using fun j : ℕ =>
    exists_raw_cell_with_parent R (2^j) (pow_pos (by norm_num : (0 : ℕ)<2) j) i hxcell
  let b (j : ℕ) := referenceBasis (rawDyadic R j).mesh (a j)
  let ξ := (R.mesh.T i).inverse x
  let g := f ∘ (R.mesh.T i).forward
  have hξ : ∀ j, ξ ∈ convexHull ℝ (range (b j)) := by
    intro j
    rw [referenceBasis_hull]
    have h := ((rawDyadic R j).mesh.T (a j)).mapsInverse (hcell j)
    simpa only [rawDyadic,rawRealization,raw_inverse,hparent j,ξ] using h
  have hvertex (j : ℕ) : f ∘ physicalVertex (rawDyadic R j).mesh (a j) = g ∘ b j := by
    funext v
    change f (((rawDyadic R j).mesh.T (a j)).forward
      ((rawDyadic R j).mesh.vertices (a j) v)) = _
    erw [raw_forward R (2^j) (by positivity),hparent j]
    rfl
  have hg : HasFDerivAt g ((fderiv ℝ f x).comp A.toContinuousLinearMap) ξ := by
    have houter : HasFDerivAt f (fderiv ℝ f x) ((R.mesh.T i).forward ξ) := by
      simpa only [ξ,(R.mesh.T i).rightInverse hxcell] using (hf x).hasFDerivAt
    exact houter.comp ξ hA
  have hnodal := FixedNodal.nodalDerivative_tendsto_of_hasFDerivAt b hg hκ hξ
    (fun j => by
      rw [referenceBasis_hull]
      exact (hbounds (2^j) (pow_pos (by norm_num : (0 : ℕ)<2) j) (a j)).2.1)
    (fun j => by
      rw [referenceBasis_hull]
      exact (hbounds (2^j) (pow_pos (by norm_num : (0 : ℕ)<2) j) (a j)).2.2)
    (by
      simpa only [b,referenceBasis_hull] using rawDyadic_reference_diameter_tendsto hd R a)
  have hcomp : Tendsto (fun j => (nodalDerivative (b j) (g ∘ b j)).comp
      A.symm.toContinuousLinearMap) atTop
      (𝓝 (((fderiv ℝ f x).comp A.toContinuousLinearMap).comp A.symm.toContinuousLinearMap)) :=
    ((continuous_id.clm_comp_const A.symm.toContinuousLinearMap).tendsto _).comp hnodal
  have he : ((fderiv ℝ f x).comp A.toContinuousLinearMap).comp A.symm.toContinuousLinearMap =
      fderiv ℝ f x := by
    ext v
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
      A.apply_symm_apply]
  rw [he] at hcomp
  convert! hcomp using 1
  funext j
  rw [hformula j (a j) (hcell j),hvertex j]
  erw [raw_inverse R (2^j) (by positivity),hparent j,hAinv.fderiv]

/-- Uniform actual derivative domination on each raw cell. The reference
shape bound and the two original Lipschitz bounds supply the constant;
no growing inverse-normalization factor survives. -/
theorem rawDyadic_ae_fderiv_bound (hd : 0 < d) (R : FixedRealization D)
    (f : E d → ℝ) {L : ℝ≥0} (hf : LipschitzWith L f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂volume,
      ∀ j : ℕ, ∀ a : Fin (rawDyadic R j).mesh.n,
        x∈((rawDyadic R j).mesh.T a).cell →
          ‖fderiv ℝ (interpolant (rawDyadic R j).mesh f) x‖ ≤ C := by
  obtain ⟨B,κ,hB,hκ,hbounds⟩ := raw_reference_bounds hd R
  let Lo : ℝ := FixedChart.commonChartBound R
  have hLo : 0 < Lo := FixedChart.commonChartBound_pos R
  let C : ℝ := ((d+1 : ℕ) : ℝ)*κ*(L : ℝ)*Lo^2
  have hdata : ∀ᵐ x ∂volume, ∀ i : Fin R.mesh.n, x∈(R.mesh.T i).cell →
      ∃ A : E d ≃L[ℝ] E d,
        HasFDerivAt (R.mesh.T i).forward A.toContinuousLinearMap ((R.mesh.T i).inverse x) ∧
        HasFDerivAt (R.mesh.T i).inverse A.symm.toContinuousLinearMap x ∧
        ‖A.toContinuousLinearMap‖ ≤ R.chartBound i ∧
        ‖A.symm.toContinuousLinearMap‖ ≤ R.chartBound i := by
    apply ae_all_iff.mpr
    intro i
    exact (ae_restrict_iff' (R.mesh.T i).compactCell.measurableSet).mp
      (original_ae_derivative_data R i)
  refine ⟨C,by positivity,?_⟩
  filter_upwards [rawDyadic_ae_fderiv R f,hdata] with x hformula hx
  intro j a hcell
  let i := rawParent R (2^j) (pow_pos (by norm_num : (0 : ℕ)<2) j) a
  have hxold : x ∈ (R.mesh.T i).cell := cell_subset R.mesh _ _ _ hcell
  obtain ⟨A,hA,hAinv,hAnorm,hAinvnorm⟩ := hx i hxold
  let b := referenceBasis (rawDyadic R j).mesh a
  let g := f ∘ (R.mesh.T i).forward
  have hg : LipschitzOnWith (L*⟨Lo,hLo.le⟩) g (convexHull ℝ (range b)) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro y hy z hz
    rw [referenceBasis_hull] at hy hz
    have hyold := raw_referenceInto R _ _ a hy
    have hzold := raw_referenceInto R _ _ a hz
    calc
      dist (g y) (g z) ≤ (L : ℝ)*dist ((R.mesh.T i).forward y) ((R.mesh.T i).forward z) :=
        hf.dist_le_mul _ _
      _ ≤ (L : ℝ)*(Lo*dist y z) := mul_le_mul_of_nonneg_left
        ((FixedChart.common_biLipschitz R i).2 y hyold z hzold).2 L.coe_nonneg
      _ = ((L*⟨Lo,hLo.le⟩ : ℝ≥0) : ℝ)*dist y z := by rw [NNReal.coe_mul]; exact (mul_assoc _ _ _).symm
  have hND : ‖nodalDerivative b (f ∘ physicalVertex (rawDyadic R j).mesh a)‖ ≤
      ((d+1 : ℕ) : ℝ)*κ*((L : ℝ)*Lo) := by
    change ‖nodalDerivative b (g ∘ b)‖ ≤ _
    have h := FixedNodal.nodalDerivative_norm_le_of_lipschitzOn b hg (κ := κ)
      (by rw [referenceBasis_hull]; exact (hbounds _ _ a).2.1)
      (by rw [referenceBasis_hull]; exact (hbounds _ _ a).2.2)
    simpa only [NNReal.coe_mul] using! h
  rw [hformula j a hcell]
  erw [raw_inverse R (2^j) (by positivity), hAinv.fderiv]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul hND (hAinvnorm.trans (FixedChart.chartBound_le_common R i))
      (norm_nonneg _) (by positivity)).trans_eq (by dsimp only [C]; ring))

end RitzPk.Completion.Geometry.FixedGrid
