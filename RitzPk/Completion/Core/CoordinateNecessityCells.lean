import RitzPk.Completion.Core.CoordinateNecessityScaledCell
import RitzPk.Completion.Core.CoordinateDefectBounds
import RitzPk.Completion.Geometry.FixedChartBounds

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.CoordinateNecessity
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Filter Metric
open scoped Classical BigOperators ENNReal NNReal

variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)}

def polynomialCoordinateResidual (T : MappedCell d) (t : Fin d)
    (p : totalDegreeSpace d k) (x : E d) : ℝ :=
  x t-p.val (T.inverse x)

def scalarCoordinateResidual (M : MappedMesh Ω) (k : ℕ)
    (i : Fin M.n) (t : Fin d) : E d → ℝ :=
  polynomialCoordinateResidual (M.T i) t (PolynomialNodal.coordinatePolynomial (k := k) M i t)

theorem scalarCoordinateResidual_eq (M : MappedMesh Ω) (k : ℕ)
    (i : Fin M.n) (t : Fin d) (x : E d) :
    scalarCoordinateResidual M k i t x = x t-PolynomialNodal.coordinateField M k i x t := by
  rw [PolynomialNodal.coordinateField_eq]
  rfl

/-- Exact whole-polynomial identification after the genuine reference
basis equivalence.  The original physical trace is retained at every x. -/
theorem normalized_coordinate_interpolant
    (M : MappedMesh Ω) (i : Fin M.n) (hk : 0 < k)
    (q : AffineBasis (Fin (d+1)) ℝ (E d)) (t : Fin d) (x : E d) :
    (referenceInterpolant q k (fun y =>
      (referenceChart (M.T i) q (CompatibleNodal.referenceBasis M i)).forward y t)).val
        ((referenceChart (M.T i) q (CompatibleNodal.referenceBasis M i)).inverse x) =
      (PolynomialNodal.coordinatePolynomial (k := k) M i t).val ((M.T i).inverse x) := by
  let b := CompatibleNodal.referenceBasis M i
  let e := AffineSimplexNormalization.basisEquiv q b
  have he := referenceInterpolant_comp_basisEquiv q b hk
    (fun y => (M.T i).forward y t) (e.symm ((M.T i).inverse x))
  rw [AffineEquiv.apply_symm_apply] at he
  exact he.symm

theorem exists_uniform_scalar_coordinate_cell_control
    (hd : 0 < d) (k : ℕ) (hk : 0 < k)
    {r R L : ℝ} (hr : 0 < r) (hR : 0 < R) (hL : 0 < L)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (Ω : TopologicalSpace.Opens (E d))
      (M : FixedRealization Ω) (i : Fin M.mesh.n),
      r ≤ physicalInradius (M.mesh.T i).refCell →
      diam (M.mesh.T i).refCell ≤ R →
      (∀ x∈(M.mesh.T i).refCell, ∀ y∈(M.mesh.T i).refCell,
        (diam (M.mesh.T i).cell/L)*dist x y ≤
          dist ((M.mesh.T i).forward x) ((M.mesh.T i).forward y) ∧
        dist ((M.mesh.T i).forward x) ((M.mesh.T i).forward y) ≤
          L*diam (M.mesh.T i).cell*dist x y) →
      ∀ (t : Fin d) (p : totalDegreeSpace d k),
        gradientCost (M.mesh.T i).cell (scalarCoordinateResidual M.mesh k i t) ≤
          ENNReal.ofReal ε*volume (M.mesh.T i).cell+
            ENNReal.ofReal A*gradientCost (M.mesh.T i).cell
              (polynomialCoordinateResidual (M.mesh.T i) t p) := by
  let q := AffineSimplexNormalization.referenceBasis d
  obtain ⟨C,hC,hNorm⟩ := exists_referenceChart_normalized_bounds hd q hr hR hL
  obtain ⟨A,hA,hError⟩ := exists_mapped_reference_error_control q hk hC ε hε
  refine ⟨A,hA,?_⟩
  intro Ω M i hrad hrefDiam hmetric t p
  let T := M.mesh.T i
  let b := CompatibleNodal.referenceBasis M.mesh i
  let N := referenceChart T q b
  let h := diam T.cell
  have hh : 0 < h := Geometry.FixedChart.cell_diameter_pos hd M.mesh i
  have href : affineBasisHull b = T.refCell := CompatibleNodal.referenceBasis_hull M.mesh i
  have hNref : N.refCell = affineBasisHull q := referenceChart_refCell T q b href
  have hNInt : ∀ᵐ x ∂volume.restrict N.cell, x∈interior N.cell :=
    CompatibleNodal.ae_cell_interior M i
  obtain ⟨hF,hG⟩ := hNorm T b href hrad hrefDiam h hh hmetric
  let f : E d → ℝ := fun y => N.forward y t
  have hf : LipschitzOnWith (Real.toNNReal (C*h)) f N.refCell := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have hcoord := PolynomialNodal.coordinate_abs_le_norm (N.forward x-N.forward y) t
    exact (show dist (f x) (f y) ≤ dist (N.forward x) (N.forward y) by
      simpa only [f,Real.dist_eq,dist_eq_norm] using! hcoord).trans
        (hF.dist_le_mul x hx y hy)
  let pn : totalDegreeSpace d k := affinePolynomialPull q b p
  have hErrorReal := hError N hNref hNInt h hh hF hG f hf pn
  have hconv : Convex ℝ N.refCell := by rw [hNref]; exact convex_convexHull ℝ _
  have hErrorE := mapped_reference_error_control_ennreal N hconv hNInt hG hf
    pn (referenceInterpolant q k f) hε.le (zero_le_one.trans hA) hErrorReal
  have hInterp : EqOn (physicalPull N (fun y => f y-(referenceInterpolant q k f).val y))
      (scalarCoordinateResidual M.mesh k i t) N.cell := by
    intro x hx
    change N.forward (N.inverse x) t-
      (referenceInterpolant q k f).val (N.inverse x)=_
    rw [N.rightInverse hx,normalized_coordinate_interpolant M.mesh i hk q t x]
    rfl
  have hPoly : EqOn (physicalPull N (fun y => f y-pn.val y))
      (polynomialCoordinateResidual T t p) N.cell := by
    intro x hx
    change N.forward (N.inverse x) t-p.val
      (AffineSimplexNormalization.basisEquiv q b
        ((AffineSimplexNormalization.basisEquiv q b).symm (T.inverse x))) = _
    rw [N.rightInverse hx,AffineEquiv.apply_symm_apply]
    rfl
  rw [gradientCost_eq_of_eqOn_interior hNInt hInterp,
    gradientCost_eq_of_eqOn_interior hNInt hPoly] at hErrorE
  exact hErrorE

def coordinateRow (t : Fin d) : E d →L[ℝ] ℝ :=
  PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) t

/-- All scalar rows control the complete operator norm, including all
off-diagonal directions.  There is no selected-block estimate. -/
theorem operatorNorm_sq_le_full_rows (A : E d →L[ℝ] E d) :
    ‖A‖^2 ≤ (d : ℝ)*∑ t : Fin d, ‖(coordinateRow t).comp A‖^2 := by
  have he : A = ∑ t : Fin d, ((coordinateRow t).comp A).smulRight
      (EuclideanSpace.basisFun (Fin d) ℝ t) := by
    ext v j
    simp [coordinateRow,PiLp.proj_apply,EuclideanSpace.basisFun_apply,PiLp.single_apply, Pi.single_apply]
  have hn : ‖A‖ ≤ ∑ t : Fin d, ‖(coordinateRow t).comp A‖ := by
    conv_lhs => rw [he]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro t ht
    rw [ContinuousLinearMap.norm_smulRight_apply,
      (EuclideanSpace.basisFun (Fin d) ℝ).norm_eq_one,mul_one]
  have hs := (sq_le_sq₀ (norm_nonneg A)
    (Finset.sum_nonneg (fun _ _ => norm_nonneg _))).mpr hn
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
    (fun _ => (1 : ℝ)) (fun t => ‖(coordinateRow t).comp A‖)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one] at hc
  exact hs.trans hc

theorem coordinate_defect_rows_ae (M : FixedRealization Ω) (k : ℕ)
    (i : Fin M.mesh.n) :
    ∀ᵐ x ∂volume.restrict (M.mesh.T i).cell,
      ‖fderiv ℝ (PolynomialNodal.coordinateField M.mesh k i) x-
        ContinuousLinearMap.id ℝ (E d)‖^2 ≤
      (d : ℝ)*∑ t : Fin d, ‖fderiv ℝ (scalarCoordinateResidual M.mesh k i t) x‖^2 := by
  filter_upwards [CompatibleNodal.ae_inverse_differentiable M i] with x hx
  have hfield := PolynomialNodal.coordinateField_hasFDerivAt M.mesh k i hx
  let A := ContinuousLinearMap.id ℝ (E d)-
    fderiv ℝ (PolynomialNodal.coordinateField M.mesh k i) x
  have hres : HasFDerivAt
      (fun y => y-PolynomialNodal.coordinateField M.mesh k i y) A x :=
    (hasFDerivAt_id x).sub hfield.differentiableAt.hasFDerivAt
  have hrows (t : Fin d) : fderiv ℝ (scalarCoordinateResidual M.mesh k i t) x =
      (coordinateRow t).comp A := by
    have he : scalarCoordinateResidual M.mesh k i t =
        (coordinateRow t) ∘ (fun y => y-PolynomialNodal.coordinateField M.mesh k i y) := by
      funext y
      simpa only [Function.comp_apply,coordinateRow,PiLp.proj_apply] using!
        scalarCoordinateResidual_eq M.mesh k i t y
    rw [he]
    exact ((coordinateRow t).hasFDerivAt.comp x hres).fderiv
  have h := operatorNorm_sq_le_full_rows A
  simp_rw [← hrows] at h
  simpa only [A,norm_sub_rev] using h

theorem coordinate_defect_cost_le_rows (M : FixedRealization Ω) (k : ℕ)
    (i : Fin M.mesh.n) :
    (∫⁻ x in (M.mesh.T i).cell,
      ENNReal.ofReal (‖fderiv ℝ (PolynomialNodal.coordinateField M.mesh k i) x-
        ContinuousLinearMap.id ℝ (E d)‖^2)) ≤
      (d : ℝ≥0∞)*∑ t : Fin d,
        gradientCost (M.mesh.T i).cell (scalarCoordinateResidual M.mesh k i t) := by
  have he : ∀ᵐ x ∂volume.restrict (M.mesh.T i).cell,
      ENNReal.ofReal (‖fderiv ℝ (PolynomialNodal.coordinateField M.mesh k i) x-
        ContinuousLinearMap.id ℝ (E d)‖^2) ≤
      (d : ℝ≥0∞)*∑ t : Fin d,
        ENNReal.ofReal (‖fderiv ℝ (scalarCoordinateResidual M.mesh k i t) x‖^2) := by
    filter_upwards [coordinate_defect_rows_ae M k i] with x hx
    have h := ENNReal.ofReal_mono hx
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)] at h
    exact h
  calc
    _ ≤ ∫⁻ x in (M.mesh.T i).cell, (d : ℝ≥0∞)*∑ t : Fin d,
        ENNReal.ofReal (‖fderiv ℝ (scalarCoordinateResidual M.mesh k i t) x‖^2) :=
      lintegral_mono_ae he
    _ = _ := by
      rw [lintegral_const_mul'' _
        (Finset.measurable_sum _ (fun t _ => gradientDensity_measurable (scalarCoordinateResidual M.mesh k i t))).aemeasurable]
      rw [lintegral_finset_sum]
      · rfl
      · intro t _
        exact gradientDensity_measurable _

end RitzPk.Completion.CoordinateNecessity
