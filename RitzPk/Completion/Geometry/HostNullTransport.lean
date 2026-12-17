import RitzPk.Geometry.HostCompletion
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Haar.Unique

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev Set MeasureTheory
open scoped ENNReal NNReal

variable {d : ℕ}

/-- A Lipschitz map on the actual null set preserves ambient Lebesgue
nullity. Both measures are Haar measures in the same finite dimension. -/
theorem lipschitzOn_image_null {f : E d → E d} {K : ℝ≥0} {s : Set (E d)}
    (hf : LipschitzOnWith K f s) (hs : volume s = 0) :
    volume (f '' s) = 0 := by
  let μ : Measure (E d) := Measure.hausdorffMeasure (Module.finrank ℝ (E d) : ℝ)
  have hμ : μ s = 0 :=
    (Measure.absolutelyContinuous_isAddHaarMeasure μ volume) hs
  have hImage : μ (f '' s) = 0 := by
    apply le_antisymm _ bot_le
    have hh := hf.hausdorffMeasure_image_le
      (show (0 : ℝ) ≤ (Module.finrank ℝ (E d) : ℝ) from Nat.cast_nonneg _)
    change μ (f '' s) ≤ _ * μ s at hh
    simpa only [hμ, mul_zero] using! hh
  exact (Measure.absolutelyContinuous_isAddHaarMeasure volume μ) hImage

/-- Both closed cells are literally images under the specified maps. -/
theorem chart_forward_image (T : MappedCell d) : T.forward '' T.refCell = T.cell := by
  apply Subset.antisymm T.mapsForward.image_subset
  intro x hx
  exact ⟨T.inverse x,T.mapsInverse hx,T.rightInverse hx⟩

theorem chart_inverse_image (T : MappedCell d) : T.inverse '' T.cell = T.refCell := by
  apply Subset.antisymm T.mapsInverse.image_subset
  intro x hx
  exact ⟨T.forward x,T.mapsForward hx,T.leftInverse hx⟩

theorem chart_ref_compact (T : MappedCell d) : IsCompact T.refCell := by
  rw [← chart_inverse_image T]
  exact T.compactCell.image_of_continuousOn T.inverseCont

theorem chart_forward_injOn (T : MappedCell d) : InjOn T.forward T.refCell := by
  intro x hx y hy hxy
  simpa only [T.leftInverse hx,T.leftInverse hy] using congrArg T.inverse hxy

theorem chart_inverse_injOn (T : MappedCell d) : InjOn T.inverse T.cell := by
  intro x hx y hy hxy
  simpa only [T.rightInverse hx,T.rightInverse hy] using congrArg T.forward hxy

/-- The original one-sided distance bounds produce both literal
Lipschitz-on-cell statements; the inverse extension is never changed. -/
theorem normalized_forward_lipschitz (H : NormalizedHost d) :
    LipschitzOnWith ⟨H.L,H.Lpos.le⟩ H.chart.forward H.chart.refCell := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  exact (H.biLip x hx y hy).2

theorem normalized_inverse_lipschitz (H : NormalizedHost d) :
    LipschitzOnWith ⟨H.L,H.Lpos.le⟩ H.chart.inverse H.chart.cell := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have h := (H.biLip (H.chart.inverse x) (H.chart.mapsInverse hx)
    (H.chart.inverse y) (H.chart.mapsInverse hy)).1
  rw [H.chart.rightInverse hx,H.chart.rightInverse hy] at h
  simpa only [mul_comm] using! (div_le_iff₀ H.Lpos).mp h

theorem chart_image_null (T : MappedCell d) {K : ℝ≥0}
    (hf : LipschitzOnWith K T.forward T.refCell)
    {s : Set (E d)} (hsub : s ⊆ T.refCell) (hs : volume s = 0) :
    volume (T.forward '' s) = 0 :=
  lipschitzOn_image_null (hf.mono hsub) hs

theorem chart_inverse_image_null (T : MappedCell d) {K : ℝ≥0}
    (hg : LipschitzOnWith K T.inverse T.cell)
    {s : Set (E d)} (hsub : s ⊆ T.cell) (hs : volume s = 0) :
    volume (T.inverse '' s) = 0 :=
  lipschitzOn_image_null (hg.mono hsub) hs

/-- Pull back an arbitrary physical AE statement along the literal
forward chart. The inverse Lipschitz estimate pays the exceptional set. -/
theorem chart_ae_forward (T : MappedCell d) {K : ℝ≥0}
    (hg : LipschitzOnWith K T.inverse T.cell) {P : E d → Prop}
    (hP : ∀ᵐ x ∂volume.restrict T.cell, P x) :
    ∀ᵐ y ∂volume.restrict T.refCell, P (T.forward y) := by
  apply (ae_restrict_iff' (chart_ref_compact T).measurableSet).mpr
  have hp := (ae_restrict_iff' T.compactCell.measurableSet).mp hP
  let N := {x : E d | ¬ (x ∈ T.cell → P x)}
  have hN : volume N = 0 := by simpa only [N] using (ae_iff.mp hp)
  have hNc : N ⊆ T.cell := by
    intro x hx
    by_contra hxc
    exact hx (fun h => False.elim (hxc h))
  have hn := chart_inverse_image_null T hg hNc hN
  apply ae_iff.mpr
  apply measure_mono_null _ hn
  intro y hy
  have hyr : y ∈ T.refCell := by
    by_contra hyr
    exact hy (fun h => False.elim (hyr h))
  refine ⟨T.forward y,?_,T.leftInverse hyr⟩
  intro h
  exact hy (fun _ => h (T.mapsForward hyr))

/-- Push forward an arbitrary reference AE statement along the literal
inverse chart, again without changing the maps off their closed cells. -/
theorem chart_ae_inverse (T : MappedCell d) {K : ℝ≥0}
    (hf : LipschitzOnWith K T.forward T.refCell) {P : E d → Prop}
    (hP : ∀ᵐ y ∂volume.restrict T.refCell, P y) :
    ∀ᵐ x ∂volume.restrict T.cell, P (T.inverse x) := by
  apply (ae_restrict_iff' T.compactCell.measurableSet).mpr
  have hp := (ae_restrict_iff' (chart_ref_compact T).measurableSet).mp hP
  let N := {y : E d | ¬ (y ∈ T.refCell → P y)}
  have hN : volume N = 0 := by simpa only [N] using (ae_iff.mp hp)
  have hNr : N ⊆ T.refCell := by
    intro y hy
    by_contra hyr
    exact hy (fun h => False.elim (hyr h))
  have hn := chart_image_null T hf hNr hN
  apply ae_iff.mpr
  apply measure_mono_null _ hn
  intro x hx
  have hxc : x ∈ T.cell := by
    by_contra hxc
    exact hx (fun h => False.elim (hxc h))
  refine ⟨T.inverse x,?_,T.rightInverse hxc⟩
  intro h
  exact hx (fun _ => h (T.mapsInverse hxc))

end RitzPk.Completion.Geometry.Host
