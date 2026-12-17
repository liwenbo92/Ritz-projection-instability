import RitzMain.Realization.ShortPathsLipschitz
import Mathlib.Analysis.Calculus.MeanValue

/-! A segment can meet a curved finite cell family in infinitely many pieces.
At any fixed point only closed cells through that point contribute to its
local right slope. The Dini fencing theorem controls the whole segment. -/

set_option autoImplicit false
noncomputable section
open Set Metric Filter Topology
open scoped NNReal

namespace RitzMain.Geometry

universe u

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- On a finite closed cover, a uniform within-cell Fréchet derivative bound
gives a uniform one-point slope bound in the filter of the entire carrier. -/
theorem eventually_norm_sub_le_of_closed_piece_derivatives
    {ι : Type u} [Finite ι] {S : Set E} (cells : ι → Set E) (g : E → F) {K : ℝ≥0}
    (hClosed : ∀ i, IsClosed (cells i)) (hCover : S ⊆ ⋃ i, cells i)
    (hD : ∀ i x, x ∈ cells i → ∃ A : E →L[ℝ] F,
      HasFDerivWithinAt g A (cells i) x ∧ ‖A‖ ≤ (K : ℝ))
    (x : E) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝[S] x, ‖g y - g x‖ ≤ ((K : ℝ) + ε) * ‖y - x‖ := by
  have hAll : ∀ᶠ y in 𝓝 x, ∀ i, y ∈ cells i →
      ‖g y - g x‖ ≤ ((K : ℝ) + ε) * ‖y - x‖ := by
    apply Filter.eventually_all.mpr
    intro i
    by_cases hx : x ∈ cells i
    · obtain ⟨A, hA, hNorm⟩ := hD i x hx
      have hRem := hA.isLittleO.def hε
      filter_upwards [eventually_nhdsWithin_iff.mp hRem] with y hy
      intro hyi
      have hTri : ‖g y - g x‖ ≤ ‖g y - g x - A (y - x)‖ + ‖A (y - x)‖ := by
        conv_lhs => rw [← sub_add_cancel (g y - g x) (A (y - x))]
        exact norm_add_le _ _
      have hLinear : ‖A (y - x)‖ ≤ (K : ℝ) * ‖y - x‖ :=
        (A.le_opNorm _).trans (mul_le_mul_of_nonneg_right hNorm (norm_nonneg _))
      have hRem' := hy hyi
      linarith
    · filter_upwards [(hClosed i).isOpen_compl.mem_nhds hx] with y hy hyi
      exact (hy hyi).elim
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [hAll] with y hy hys
  obtain ⟨i, hyi⟩ := mem_iUnion.mp (hCover hys)
  exact hy i hyi

/-- The full segment estimate follows from continuous gluing and the
within-cell derivative bound, even with infinitely many cell crossings. -/
theorem dist_image_le_of_closed_piece_derivatives_on_segment
    {ι : Type u} [Finite ι] {S : Set E} (cells : ι → Set E) (g : E → F) {K : ℝ≥0}
    (hClosed : ∀ i, IsClosed (cells i)) (hCover : S ⊆ ⋃ i, cells i)
    (hCont : ContinuousOn g S)
    (hD : ∀ i x, x ∈ cells i → ∃ A : E →L[ℝ] F,
      HasFDerivWithinAt g A (cells i) x ∧ ‖A‖ ≤ (K : ℝ))
    {x y : E} (hSeg : segment ℝ x y ⊆ S) :
    dist (g x) (g y) ≤ (K : ℝ) * dist x y := by
  let p (t : ℝ) := x + t • (y - x)
  let D := ‖y - x‖
  let C := (K : ℝ) * D
  let Q (t : ℝ) := ‖g (p t) - g x‖
  have hp : Continuous p := continuous_const.add (continuous_id.smul continuous_const)
  have hMaps : MapsTo p (Icc 0 1) S := by
    intro t ht
    apply hSeg
    rw [segment_eq_image']
    exact mem_image_of_mem _ ht
  have hQ : ContinuousOn Q (Icc 0 1) :=
    ((hCont.comp hp.continuousOn hMaps).sub continuousOn_const).norm
  have h0 : Q 0 ≤ C * 0 := by simp [Q, p]
  have hLine : ContinuousOn (fun t : ℝ => C * t) (Icc 0 1) :=
    (continuous_const.mul continuous_id).continuousOn
  have hDerivative (t : ℝ) (_ht : t ∈ Ico 0 1) :
      HasDerivWithinAt (fun s : ℝ => C * s) C (Ici t) t := by
    simpa only [id_eq, mul_one] using (hasDerivWithinAt_id t (Ici t)).const_mul C
  have hSlope (t : ℝ) (ht : t ∈ Ico 0 1) (r : ℝ) (hr : C < r) :
      ∃ᶠ s in 𝓝[>] t, slope Q t s < r := by
    let ε := (r - C) / (2 * (D + 1))
    have hD0 : 0 ≤ D := norm_nonneg _
    have hDen : 0 < 2 * (D + 1) := by positivity
    have hε : 0 < ε := div_pos (sub_pos.mpr hr) hDen
    have hεD : ε * (2 * (D + 1)) = r - C := by
      dsimp only [ε]
      rw [div_mul_cancel₀ _ hDen.ne']
    have hCoef : ((K : ℝ) + ε) * D < r := by
      dsimp only [C] at hεD hr
      nlinarith [mul_nonneg hε.le hD0]
    have hRight : ∀ᶠ s : ℝ in 𝓝[>] t, t < s := self_mem_nhdsWithin
    have hLeft : ∀ᶠ s : ℝ in 𝓝[>] t, s < 1 :=
      (show ∀ᶠ s : ℝ in 𝓝 t, s < 1 from Iio_mem_nhds ht.2).filter_mono
        nhdsWithin_le_nhds
    have hTend : Tendsto p (𝓝[>] t) (𝓝[S] (p t)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨hp.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [hRight, hLeft] with s hs₁ hs₂
      exact hMaps ⟨ht.1.trans hs₁.le, hs₂.le⟩
    have hNear := hTend.eventually
      (eventually_norm_sub_le_of_closed_piece_derivatives cells g hClosed hCover hD (p t) hε)
    apply Eventually.frequently
    filter_upwards [hNear, hRight] with s hs hts
    have hpDiff : ‖p s - p t‖ = (s - t) * D := by
      have heq : p s - p t = (s - t) • (y - x) := by
        dsimp only [p]
        rw [add_sub_add_left_eq_sub, sub_smul]
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hts)]
    rw [hpDiff] at hs
    have hQdiff : Q s - Q t ≤ ‖g (p s) - g (p t)‖ := by
      dsimp only [Q]
      simpa only [sub_sub_sub_cancel_right] using
        norm_sub_norm_le (g (p s) - g x) (g (p t) - g x)
    rw [slope_def_field]
    apply (div_lt_iff₀ (sub_pos.mpr hts)).mpr
    have h := mul_lt_mul_of_pos_right hCoef (sub_pos.mpr hts)
    nlinarith [hQdiff.trans hs]
  have hEnd := image_le_of_liminf_slope_right_le_deriv_boundary hQ h0 hLine hDerivative hSlope
    (right_mem_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1))
  have hp1 : p 1 = y := by simp [p]
  dsimp only [Q] at hEnd
  rw [hp1, mul_one] at hEnd
  rw [dist_comm (g x) (g y), dist_comm x y, dist_eq_norm, dist_eq_norm]
  exact hEnd

end RitzMain.Geometry
