import RitzPk.Completion.Geometry.FixedGridApproximation

/-!
# A shared dominated-convergence argument for actual nodal interpolants

The input is a sequence of genuine fixed realizations on the same open
set, shrinking physical maximum diameter, and actual a.e. derivative
consistency and domination for its interpolants. The theorem constructs
all-later full-Pk H01 approximants. Geometry-specific producers must prove
the derivative hypotheses; they are not inserted into public existence
statements. The one compact support enlargement is paid only once.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.NodalApproximation
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open Set Metric MeasureTheory Filter CompatibleNodal
open Geometry.FixedGrid
open scoped Classical BigOperators NNReal ENNReal Distributions Topology

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}

/-- Actual AE derivative convergence inside D, together with eventual
compact support, gives the error limit on the whole ambient space. -/
theorem derivativeError_ae_tendsto (M : ℕ → FixedRealization D)
    (f : E d → ℝ) (K : Set (E d)) (hK : IsClosed K)
    (hKD : K ⊆ (D : Set (E d))) (hfK : tsupport f ⊆ K)
    (hstar : ∀ᶠ j in atTop, ∀ (a : Fin (M j).mesh.n) (v : Fin (d+1)),
      f (physicalVertex (M j).mesh a v) ≠ 0 → ((M j).mesh.T a).cell ⊆ K)
    (hderiv : ∀ᵐ x ∂volume, x ∈ (D : Set (E d)) →
      Tendsto (fun j => fderiv ℝ (interpolant (M j).mesh f) x)
        atTop (𝓝 (fderiv ℝ f x))) :
    ∀ᵐ x ∂volume,
      Tendsto (fun j => nodalDerivativeError (M j).mesh f x) atTop (𝓝 0) := by
  filter_upwards [hderiv] with x hx
  by_cases hxK : x ∈ K
  · have ht := ENNReal.tendsto_ofReal
      (((hx (hKD hxK)).sub_const (fderiv ℝ f x)).norm.pow 2)
    simpa only [nodalDerivativeError, sub_self, norm_zero,
      zero_pow (by decide : 2 ≠ 0), ENNReal.ofReal_zero] using ht
  · apply ENNReal.tendsto_nhds_zero.mpr
    intro ε hε
    filter_upwards [hstar] with j hj
    have hI := interpolant_tsupport_subset (M j) f K hj hK
    have hi : fderiv ℝ (interpolant (M j).mesh f) x = 0 :=
      fderiv_of_notMem_tsupport ℝ (fun h => hxK (hI h))
    have hf₀ : fderiv ℝ f x = 0 :=
      fderiv_of_notMem_tsupport ℝ (fun h => hxK (hfK h))
    simp only [nodalDerivativeError, hi, hf₀, sub_self, norm_zero,
      zero_pow (by decide : 2 ≠ 0), ENNReal.ofReal_zero]
    exact bot_le

theorem derivativeError_domination (M : ℕ → FixedRealization D)
    (f : E d → ℝ) {L : ℝ≥0} (hf : LipschitzWith L f)
    (K : Set (E d)) (hK : IsClosed K) (hKD : K ⊆ (D : Set (E d)))
    (hfK : tsupport f ⊆ K)
    (hstar : ∀ᶠ j in atTop, ∀ (a : Fin (M j).mesh.n) (v : Fin (d+1)),
      f (physicalVertex (M j).mesh a v) ≠ 0 → ((M j).mesh.T a).cell ⊆ K)
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ᵐ x ∂volume, ∀ j, x ∈ (D : Set (E d)) →
      ‖fderiv ℝ (interpolant (M j).mesh f) x‖ ≤ C) :
    ∀ᶠ j in atTop, ∀ᵐ x ∂volume,
      nodalDerivativeError (M j).mesh f x ≤
        K.indicator (fun _ => ENNReal.ofReal ((C+(L : ℝ))^2)) x := by
  filter_upwards [hstar] with j hj
  filter_upwards [hbound] with x hx
  by_cases hxK : x ∈ K
  · rw [Set.indicator_of_mem hxK]
    apply ENNReal.ofReal_le_ofReal
    apply (sq_le_sq₀ (norm_nonneg _) (add_nonneg hC L.coe_nonneg)).mpr
    exact (norm_sub_le _ _).trans
      (add_le_add (hx j (hKD hxK)) (norm_fderiv_le_of_lipschitz ℝ hf))
  · have hI := interpolant_tsupport_subset (M j) f K hj hK
    have hi : fderiv ℝ (interpolant (M j).mesh f) x = 0 :=
      fderiv_of_notMem_tsupport ℝ (fun h => hxK (hI h))
    have hf₀ : fderiv ℝ f x = 0 :=
      fderiv_of_notMem_tsupport ℝ (fun h => hxK (hfK h))
    simp only [nodalDerivativeError, hi, hf₀, sub_self, norm_zero,
      zero_pow (by decide : 2 ≠ 0), ENNReal.ofReal_zero,
      Set.indicator_of_notMem hxK, le_refl]

theorem derivativeEnergy_tendsto (M : ℕ → FixedRealization D)
    (f : E d → ℝ) {L : ℝ≥0} (hL : LipschitzWith L f)
    (K : Set (E d)) (hK : IsCompact K) (hKD : K ⊆ (D : Set (E d)))
    (hfK : tsupport f ⊆ K)
    (hstar : ∀ᶠ j in atTop, ∀ (a : Fin (M j).mesh.n) (v : Fin (d+1)),
      f (physicalVertex (M j).mesh a v) ≠ 0 → ((M j).mesh.T a).cell ⊆ K)
    (hderiv : ∀ᵐ x ∂volume, x ∈ (D : Set (E d)) →
      Tendsto (fun j => fderiv ℝ (interpolant (M j).mesh f) x)
        atTop (𝓝 (fderiv ℝ f x)))
    (hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂volume, ∀ j,
      x ∈ (D : Set (E d)) → ‖fderiv ℝ (interpolant (M j).mesh f) x‖ ≤ C) :
    Tendsto (fun j => ∫⁻ x, nodalDerivativeError (M j).mesh f x)
      atTop (𝓝 0) := by
  obtain ⟨C, hC, hcap⟩ := hbound
  let cap := K.indicator (fun _ : E d => ENNReal.ofReal ((C+(L : ℝ))^2))
  have hfin : (∫⁻ x, cap x) ≠ ⊤ := by
    rw [lintegral_indicator hK.measurableSet, lintegral_const, Measure.restrict_apply_univ]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK.measure_lt_top.ne
  simpa only [lintegral_zero] using
    (tendsto_lintegral_filter_of_dominated_convergence
      (μ := volume) (l := atTop)
      (F := fun j x => nodalDerivativeError (M j).mesh f x)
      (f := fun _ => 0) cap
      (Eventually.of_forall (fun j => nodalDerivativeError_measurable _ _))
      (derivativeError_domination M f hL K hK.isClosed hKD hfK hstar hC hcap)
      hfin (derivativeError_ae_tendsto M f K hK.isClosed hKD hfK hstar hderiv))

theorem valueEnergy_tendsto (hd : 0 < d) (M : ℕ → FixedRealization D)
    (hfine : Tendsto (fun j => (M j).mesh.maxDiameter) atTop (𝓝 0))
    (f : E d → ℝ) {L : ℝ≥0} (hf : LipschitzWith L f)
    (K : Set (E d)) (hK : IsCompact K) (hKD : K ⊆ (D : Set (E d)))
    (hfK : tsupport f ⊆ K)
    (hstar : ∀ᶠ j in atTop, ∀ (a : Fin (M j).mesh.n) (v : Fin (d+1)),
      f (physicalVertex (M j).mesh a v) ≠ 0 → ((M j).mesh.T a).cell ⊆ K) :
    Tendsto (fun j => ∫⁻ x, nodalValueError (M j).mesh f x) atTop (𝓝 0) := by
  let H (j : ℕ) := (M j).mesh.maxDiameter
  have hsmall : Tendsto (fun j => ENNReal.ofReal (((L : ℝ)*H j)^2)*volume K)
      atTop (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal ((hfine.const_mul (L : ℝ)).pow 2)
    have h' := ENNReal.Tendsto.mul_const (b := volume K) h (Or.inr hK.measure_lt_top.ne)
    simpa only [mul_zero, zero_pow (by decide : 2 ≠ 0), ENNReal.ofReal_zero,
      zero_mul] using h'
  have hbound : ∀ᶠ j in atTop, (∫⁻ x, nodalValueError (M j).mesh f x) ≤
      ENNReal.ofReal (((L : ℝ)*H j)^2)*volume K := by
    filter_upwards [hstar] with j hj
    have h := lintegral_mono (μ := volume) (nodalValueError_le (M j) f hf K hKD hfK hj
      (Geometry.FixedChart.diameters_pos hd (M j).mesh).2.le
      (cell_diameter_le_maximum (M j).mesh))
    simpa only [lintegral_indicator hK.measurableSet, lintegral_const,
      Measure.restrict_apply_univ] using h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsmall
    (Eventually.of_forall (fun _ => bot_le)) hbound

theorem test_errorEnergy_tendsto (hd : 0 < d) (M : ℕ → FixedRealization D)
    (hfine : Tendsto (fun j => (M j).mesh.maxDiameter) atTop (𝓝 0))
    (φ : TestFunction D ℝ ⊤)
    (hderiv : ∀ᵐ x ∂volume, x ∈ (D : Set (E d)) →
      Tendsto (fun j => fderiv ℝ (interpolant (M j).mesh φ) x)
        atTop (𝓝 (fderiv ℝ (φ : E d → ℝ) x)))
    (hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂volume, ∀ j,
      x ∈ (D : Set (E d)) → ‖fderiv ℝ (interpolant (M j).mesh φ) x‖ ≤ C) :
    Tendsto (fun j => nodalErrorEnergy (M j).mesh φ) atTop (𝓝 0) := by
  obtain ⟨δ, hδ, hK, hKD⟩ := compact_test_support_enlargement D φ
  let K := cthickening δ (tsupport (φ : E d → ℝ))
  have hφK : tsupport (φ : E d → ℝ) ⊆ K := self_subset_cthickening _
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    φ.hasCompactSupport φ.contDiff (by simp)
  have hstar : ∀ᶠ j in atTop, ∀ (a : Fin (M j).mesh.n) (v : Fin (d+1)),
      φ (physicalVertex (M j).mesh a v) ≠ 0 → ((M j).mesh.T a).cell ⊆ K := by
    filter_upwards [hfine.eventually (gt_mem_nhds hδ)] with j hj
    exact fun a v hv => active_cell_subset_thickening (M j).mesh φ hj.le a v hv
  have hv := valueEnergy_tendsto hd M hfine φ hL K hK hKD hφK hstar
  have hg := derivativeEnergy_tendsto M φ hL K hK hKD hφK hstar hderiv hbound
  simpa only [nodalErrorEnergy, zero_add] using hv.add hg

/-- Full-Pk approximation on every sufficiently late actual mesh. The
constructed nodal function is the same function whose derivative and
support were estimated above. All H01 inputs follow from the graph closure. -/
theorem allLater_H01Approximation (hd : 0 < d) (M : ℕ → FixedRealization D)
    (hfine : Tendsto (fun j => (M j).mesh.maxDiameter) atTop (𝓝 0))
    (hderiv : ∀ φ : TestFunction D ℝ ⊤, ∀ᵐ x ∂volume,
      x ∈ (D : Set (E d)) →
      Tendsto (fun j => fderiv ℝ (interpolant (M j).mesh φ) x)
        atTop (𝓝 (fderiv ℝ (φ : E d → ℝ) x)))
    (hbound : ∀ φ : TestFunction D ℝ ⊤, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᵐ x ∂volume, ∀ j, x ∈ (D : Set (E d)) →
        ‖fderiv ℝ (interpolant (M j).mesh φ) x‖ ≤ C)
    (k : ℕ) (hk : 1 ≤ k) :
    ∀ u : H01 D, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      ∃ v : (((M j).mesh).pkStage k).V, ‖u-(show H01 D from v.val)‖ < ε := by
  apply allLater_H01Approximation_of_tests D (fun j => (((M j).mesh).pkStage k).V)
  intro φ ε hε
  obtain ⟨δ, hδ, hK, hKD⟩ := compact_test_support_enlargement D φ
  let K := cthickening δ (tsupport (φ : E d → ℝ))
  have hεsq : (0 : ℝ≥0∞) < ENNReal.ofReal (ε^2) :=
    ENNReal.ofReal_pos.mpr (sq_pos_of_pos hε)
  filter_upwards [hfine.eventually (gt_mem_nhds hδ),
    (test_errorEnergy_tendsto hd M hfine φ (hderiv φ) (hbound φ)).eventually
      (gt_mem_nhds hεsq)] with j hj herror
  have hstar : ∀ (a : Fin (M j).mesh.n) (v : Fin (d+1)),
      φ (physicalVertex (M j).mesh a v) ≠ 0 → ((M j).mesh.T a).cell ⊆ K :=
    fun a v hv => active_cell_subset_thickening (M j).mesh φ hj.le a v hv
  obtain ⟨v, hv, hDv⟩ := exists_fullMappedPk_interpolant (M j) φ K hstar k hk hK hKD
  refine ⟨v, ?_⟩
  have hnorm : ENNReal.ofReal (‖H01_test D φ-(show H01 D from v.val)‖^2) ≤
      nodalErrorEnergy (M j).mesh φ := by
    simpa only [nodalErrorEnergy, nodalValueError, nodalDerivativeError,
      gradient, ← map_sub, LinearIsometryEquiv.norm_map] using
      H01_error_le_representative_energy φ (show H01 D from v.val) (interpolant (M j).mesh φ) hv hDv
  have hreal : ‖H01_test D φ-(show H01 D from v.val)‖^2 < ε^2 :=
    (ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hε)).mp (hnorm.trans_lt herror)
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hreal

end RitzPk.Completion.NodalApproximation
