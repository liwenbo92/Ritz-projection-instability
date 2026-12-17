import RitzPk.Completion.Geometry.FixedChartBounds
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.NormalizedReference
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric MeasureTheory
open scoped ENNReal NNReal

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}

/-- The full-dimensional Hausdorff measure, used with its actual Haar
instance. No normalization factor relative to volume is needed. -/
abbrev referenceMeasure (d : ℕ) : Measure (E d) :=
  Measure.hausdorffMeasure (Module.finrank ℝ (E d) : ℝ)

theorem reference_diameter_le_of_normalized_lower
    (M : MappedMesh D) (i : Fin M.n) {L : ℝ} (hL : 0 < L)
    (hdiam : 0 < diam (M.T i).cell)
    (hlower : ∀ x ∈ (M.T i).refCell, ∀ y ∈ (M.T i).refCell,
      (diam (M.T i).cell / L) * dist x y ≤
        dist ((M.T i).forward x) ((M.T i).forward y)) :
    diam (M.T i).refCell ≤ L := by
  apply Metric.diam_le_of_forall_dist_le hL.le
  intro x hx y hy
  have h := (hlower x hx y hy).trans (Metric.dist_le_diam_of_mem
    (M.T i).compactCell.isBounded ((M.T i).mapsForward hx) ((M.T i).mapsForward hy))
  have h' : dist x y ≤ diam (M.T i).cell / (diam (M.T i).cell / L) :=
    (le_div_iff₀ (div_pos hdiam hL)).mpr (by simpa only [mul_comm] using h)
  convert h' using 1 <;> field_simp [hdiam.ne',hL.ne']

/-- This works for the actual nonlinear physical carrier, not only for
affine simplices. The selected radius is strictly below the supremum. -/
theorem physical_ball_of_shape (hd : 0 < d) (T : MappedCell d)
    {κ : ℝ} (hκ : 0 < κ) (hdiam : 0 < diam T.cell)
    (hin : 0 < physicalInradius T.cell)
    (hshape : diam T.cell / physicalInradius T.cell ≤ κ) :
    ∃ c : E d, closedBall c (diam T.cell / (2 * κ)) ⊆ T.cell := by
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  letI : Nontrivial (E d) := inferInstance
  have hne : T.cell.Nonempty := by
    by_contra h
    have he : T.cell = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    rw [he, Metric.diam_empty] at hdiam; exact (lt_irrefl _ hdiam)
  have hbound : diam T.cell ≤ κ * physicalInradius T.cell :=
    (div_le_iff₀ hin).mp hshape
  have hsmall : diam T.cell / (2 * κ) < physicalInradius T.cell := by
    apply (div_lt_iff₀ (by positivity : 0 < 2 * κ)).mpr
    nlinarith [mul_pos hκ hin]
  obtain ⟨r,⟨_hr,c,hball⟩,hlarge⟩ :=
    (lt_csSup_iff (inscribedRadii_bddAbove T.compactCell.isBounded)
      (inscribedRadii_nonempty hne)).mp hsmall
  exact ⟨c,(closedBall_subset_closedBall hlarge.le).trans hball⟩

/-- The lower reference measure is fixed by d,L,kappa before the actual
mesh, its domain, its cell index, or any later refinement level. -/
theorem exists_reference_measure_lower (hd : 0 < d)
    (L κ : ℝ) (hL : 0 < L) (hκ : 0 < κ) :
    ∃ v : ℝ, 0 < v ∧
      ∀ (T : MappedCell d), 0 < diam T.cell →
        (∀ x ∈ T.refCell, ∀ y ∈ T.refCell,
          dist (T.forward x) (T.forward y) ≤ L * diam T.cell * dist x y) →
        0 < physicalInradius T.cell →
        diam T.cell / physicalInradius T.cell ≤ κ →
        v ≤ (referenceMeasure d).real T.refCell := by
  let μ : Measure (E d) := referenceMeasure d
  let n : ℕ := Module.finrank ℝ (E d)
  let K : ℝ≥0 := ⟨L,hL.le⟩
  let r : ℝ := 1 / (2 * κ)
  have hr : 0 < r := by dsimp only [r]; positivity
  have hBallPos : 0 < μ (ball (0 : E d) r) :=
    isOpen_ball.measure_pos μ (nonempty_ball.mpr hr)
  have hBallFin : μ (ball (0 : E d) r) ≠ ∞ :=
    ne_of_lt ((measure_mono ball_subset_closedBall).trans_lt
      (isCompact_closedBall (0 : E d) r).measure_lt_top)
  have hBallReal : 0 < μ.real (ball (0 : E d) r) :=
    ENNReal.toReal_pos hBallPos.ne' hBallFin
  let v : ℝ := μ.real (ball (0 : E d) r) / L^n
  refine ⟨v,div_pos hBallReal (pow_pos hL n),?_⟩
  intro T hdiam hupper hin hshape
  obtain ⟨c,hball⟩ := physical_ball_of_shape hd T hκ hdiam hin hshape
  let f : E d → E d := fun x => (diam T.cell)⁻¹ • (T.forward x - c)
  have hf : LipschitzOnWith K f T.refCell := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have he : f x - f y = (diam T.cell)⁻¹ • (T.forward x - T.forward y) := by
      dsimp only [f]
      simp only [smul_sub]
      abel
    rw [dist_eq_norm,he,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hdiam),← dist_eq_norm]
    calc
      _ ≤ (diam T.cell)⁻¹ * (L * diam T.cell * dist x y) :=
        mul_le_mul_of_nonneg_left (hupper x hx y hy) (inv_nonneg.mpr hdiam.le)
      _ = L * dist x y := by field_simp [hdiam.ne']
  have hcontains : ball (0 : E d) r ⊆ f '' T.refCell := by
    intro z hz
    let y : E d := c + diam T.cell • z
    have hyball : y ∈ closedBall c (diam T.cell / (2 * κ)) := by
      rw [mem_closedBall,dist_eq_norm]
      have he : y-c = diam T.cell • z := by dsimp only [y]; abel
      rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos hdiam]
      have hz' : ‖z‖ < r := by simpa only [mem_ball,dist_zero_right] using hz
      have h := mul_le_mul_of_nonneg_left hz'.le hdiam.le
      simpa only [r,mul_one_div] using h
    have hy : y ∈ T.cell := hball hyball
    refine ⟨T.inverse y,T.mapsInverse hy,?_⟩
    dsimp only [f]
    rw [T.rightInverse hy]
    have he : y-c = diam T.cell • z := by dsimp only [y]; abel
    rw [he,smul_smul,inv_mul_cancel₀ hdiam.ne',one_smul]
  have hHaus := hf.hausdorffMeasure_image_le
    (show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n)
  have hscaled : μ (ball (0 : E d) r) ≤
      (K : ℝ≥0∞)^n * μ T.refCell := by
    have h := (measure_mono hcontains).trans hHaus
    simpa only [μ,referenceMeasure,n,ENNReal.rpow_natCast] using h
  have hRefFin : μ T.refCell ≠ ∞ :=
    (Host.chart_ref_compact T).measure_lt_top.ne
  have hfinite : (K : ℝ≥0∞)^n * μ T.refCell ≠ ∞ :=
    ENNReal.mul_ne_top (by simp) hRefFin
  have hreal := ENNReal.toReal_mono hfinite hscaled
  rw [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.coe_toReal] at hreal
  exact (div_le_iff₀ (pow_pos hL n)).mpr (by simpa only [mul_comm] using! hreal)

end RitzPk.Completion.Geometry.NormalizedReference
