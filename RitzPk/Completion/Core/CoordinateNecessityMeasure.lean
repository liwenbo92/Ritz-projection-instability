import RitzPk.Completion.Geometry.HostNullTransport
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.CoordinateNecessity
open RitzMain.Analysis.Sobolev Set MeasureTheory
open scoped ENNReal NNReal

variable {d : ℕ}

/-- Quantitative volume control on every subset of the literal
Lipschitz domain, including nonmeasurable subsets. -/
theorem lipschitzOn_volume_image_le
    {f : E d → E d} {K : ℝ≥0} {S : Set (E d)}
    (hf : LipschitzOnWith K f S) :
    volume (f '' S) ≤ (K : ℝ≥0∞)^d * volume S := by
  let μ : Measure (E d) :=
    Measure.hausdorffMeasure (Module.finrank ℝ (E d) : ℝ)
  let c : ℝ≥0 := Measure.addHaarScalarFactor volume μ
  have hvolume : (volume : Measure (E d)) = c • μ :=
    Measure.isAddLeftInvariant_eq_smul volume μ
  have hHaus : μ (f '' S) ≤ (K : ℝ≥0∞)^d*μ S := by
    have h := hf.hausdorffMeasure_image_le
      (show (0 : ℝ) ≤ (Module.finrank ℝ (E d) : ℝ) from Nat.cast_nonneg _)
    simpa only [μ,ENNReal.rpow_natCast,E,finrank_euclideanSpace_fin] using h
  have hscale (A : Set (E d)) : volume A = (c : ℝ≥0∞)*μ A := by
    rw [hvolume,Measure.smul_apply]
    rfl
  calc
    _ = (c : ℝ≥0∞)*μ (f '' S) := hscale _
    _ ≤ (c : ℝ≥0∞)*((K : ℝ≥0∞)^d*μ S) := mul_le_mul_left' hHaus _
    _ = (K : ℝ≥0∞)^d*volume S := by rw [hscale]; ac_rfl

theorem chart_inverse_preimage_inter (T : MappedCell d) (A : Set (E d)) :
    T.inverse ⁻¹' A ∩ T.cell = T.forward '' (A ∩ T.refCell) := by
  ext x
  constructor
  · rintro ⟨hxA,hx⟩
    exact ⟨T.inverse x,⟨hxA,T.mapsInverse hx⟩,T.rightInverse hx⟩
  · rintro ⟨y,⟨hyA,hy⟩,rfl⟩
    exact ⟨by simpa only [mem_preimage,T.leftInverse hy] using hyA,T.mapsForward hy⟩

theorem chart_inverse_image_preimage_inter (T : MappedCell d) (A : Set (E d)) :
    T.inverse '' (T.inverse ⁻¹' A ∩ T.cell) = A ∩ T.refCell := by
  ext y
  constructor
  · rintro ⟨x,⟨hxA,hx⟩,rfl⟩
    exact ⟨hxA,T.mapsInverse hx⟩
  · rintro ⟨hyA,hy⟩
    exact ⟨T.forward y,⟨by simpa only [mem_preimage,T.leftInverse hy] using hyA,
      T.mapsForward hy⟩,T.leftInverse hy⟩

/-- The actual inverse pushforward is dominated by reference volume
times the forward Lipschitz constant to the physical dimension. -/
theorem chart_inverse_map_measure_le (T : MappedCell d) {K : ℝ≥0}
    (hf : LipschitzOnWith K T.forward T.refCell) :
    Measure.map T.inverse (volume.restrict T.cell) ≤
      (K : ℝ≥0∞)^d • volume.restrict T.refCell := by
  apply Measure.le_iff.mpr
  intro A hA
  rw [Measure.map_apply T.inverseMeasurable hA,
    Measure.restrict_apply (hA.preimage T.inverseMeasurable),
    Measure.smul_apply,Measure.restrict_apply hA]
  change volume (T.inverse ⁻¹' A ∩ T.cell) ≤ (K : ℝ≥0∞)^d*volume (A ∩ T.refCell)
  rw [chart_inverse_preimage_inter]
  exact lipschitzOn_volume_image_le (hf.mono inter_subset_right)

/-- The complementary measure domination uses the actual inverse
Lipschitz bound.  No global inverse or image measurability is postulated. -/
theorem reference_measure_le_chart_inverse_map (T : MappedCell d) {K : ℝ≥0}
    (hg : LipschitzOnWith K T.inverse T.cell) :
    volume.restrict T.refCell ≤
      (K : ℝ≥0∞)^d • Measure.map T.inverse (volume.restrict T.cell) := by
  apply Measure.le_iff.mpr
  intro A hA
  rw [Measure.restrict_apply hA,Measure.smul_apply,
    Measure.map_apply T.inverseMeasurable hA,
    Measure.restrict_apply (hA.preimage T.inverseMeasurable)]
  change volume (A ∩ T.refCell) ≤ (K : ℝ≥0∞)^d*volume (T.inverse ⁻¹' A ∩ T.cell)
  rw [← chart_inverse_image_preimage_inter T A]
  exact lipschitzOn_volume_image_le (hg.mono inter_subset_right)

/-- Actual physical integrals of a reference density pulled through
the prescribed inverse.  Measurability is a property of the density,
not an extra chart extension. -/
theorem chart_lintegral_inverse_le (T : MappedCell d) {K : ℝ≥0}
    (hf : LipschitzOnWith K T.forward T.refCell)
    {g : E d → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ x in T.cell, g (T.inverse x)) ≤
      (K : ℝ≥0∞)^d*(∫⁻ y in T.refCell, g y) := by
  calc
    _ = ∫⁻ y, g y ∂Measure.map T.inverse (volume.restrict T.cell) :=
      (lintegral_map hg T.inverseMeasurable).symm
    _ ≤ ∫⁻ y, g y ∂((K : ℝ≥0∞)^d • volume.restrict T.refCell) :=
      lintegral_mono' (chart_inverse_map_measure_le T hf) le_rfl
    _ = _ := by rw [lintegral_smul_measure]; rfl

/-- The reverse integral estimate is the actual reference energy
bound needed when transporting an arbitrary full-polynomial competitor. -/
theorem reference_lintegral_le_chart_inverse (T : MappedCell d) {K : ℝ≥0}
    (hInv : LipschitzOnWith K T.inverse T.cell)
    {g : E d → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ y in T.refCell, g y) ≤
      (K : ℝ≥0∞)^d*(∫⁻ x in T.cell, g (T.inverse x)) := by
  calc
    _ ≤ ∫⁻ y, g y ∂((K : ℝ≥0∞)^d •
        Measure.map T.inverse (volume.restrict T.cell)) :=
      lintegral_mono' (reference_measure_le_chart_inverse_map T hInv) le_rfl
    _ = (K : ℝ≥0∞)^d*(∫⁻ y, g y ∂Measure.map T.inverse (volume.restrict T.cell)) := by
      rw [lintegral_smul_measure]
      rfl
    _ = _ := by rw [lintegral_map hg T.inverseMeasurable]

end RitzPk.Completion.CoordinateNecessity
