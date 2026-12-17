import RitzPk.Completion.Geometry.FixedGridDifferentiation
import RitzPk.Completion.Core.H01RepresentativeError
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.FixedGrid
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open Set Metric MeasureTheory Filter CompatibleNodal
open scoped Classical BigOperators NNReal ENNReal Distributions Topology

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}

def nodalValueError (M : MappedMesh D) (f : E d → ℝ) (x : E d) : ℝ≥0∞ :=
  ENNReal.ofReal (‖interpolant M f x-f x‖^2)

def nodalDerivativeError (M : MappedMesh D) (f : E d → ℝ) (x : E d) : ℝ≥0∞ :=
  ENNReal.ofReal (‖fderiv ℝ (interpolant M f) x-fderiv ℝ f x‖^2)

def nodalErrorEnergy (M : MappedMesh D) (f : E d → ℝ) : ℝ≥0∞ :=
  (∫⁻ x, nodalValueError M f x)+(∫⁻ x, nodalDerivativeError M f x)

theorem nodalDerivativeError_measurable (M : MappedMesh D) (f : E d → ℝ) :
    Measurable (nodalDerivativeError M f) :=
  ENNReal.continuous_ofReal.measurable.comp
    (((measurable_fderiv ℝ (interpolant M f)).sub (measurable_fderiv ℝ f)).norm.pow_const 2)

/-- Convergence is on the actual physical space. Outside the fixed
compact support neighborhood both derivatives are eventually exactly
zero, while inside it the original closed-cell cover supplies a cell. -/
theorem rawDyadic_ae_derivativeError_tendsto (hd : 0 < d) (R : FixedRealization D)
    (f : E d → ℝ) (hf : Differentiable ℝ f)
    (K : Set (E d)) (hK : IsClosed K) (hKD : K ⊆ (D : Set (E d)))
    (hfK : tsupport f ⊆ K)
    (hstar : ∀ᶠ j in atTop, ∀ (i : Fin (rawDyadic R j).mesh.n) (a : Fin (d+1)),
      f (physicalVertex (rawDyadic R j).mesh i a) ≠ 0 →
        ((rawDyadic R j).mesh.T i).cell ⊆ K) :
    ∀ᵐ x ∂volume,
      Tendsto (fun j => nodalDerivativeError (rawDyadic R j).mesh f x) atTop (𝓝 0) := by
  have hcells : ∀ᵐ x ∂volume, ∀ i : Fin R.mesh.n, x∈(R.mesh.T i).cell →
      Tendsto (fun j => fderiv ℝ (interpolant (rawDyadic R j).mesh f) x)
        atTop (𝓝 (fderiv ℝ f x)) := by
    apply ae_all_iff.mpr
    intro i
    exact (ae_restrict_iff' (R.mesh.T i).compactCell.measurableSet).mp
      (rawDyadic_ae_fderiv_tendsto_on_cell hd R f hf i)
  filter_upwards [hcells] with x hx
  by_cases hxK : x∈K
  · have hxD := subset_closure (hKD hxK)
    rw [R.mesh.cover] at hxD
    obtain ⟨i,hi⟩ := mem_iUnion.mp hxD
    have ht := ENNReal.tendsto_ofReal (((hx i hi).sub_const (fderiv ℝ f x)).norm.pow 2)
    simpa only [nodalDerivativeError,sub_self,norm_zero,zero_pow (by decide : 2≠0),
      ENNReal.ofReal_zero] using ht
  · apply ENNReal.tendsto_nhds_zero.mpr
    intro ε hε
    filter_upwards [hstar] with j hj
    have hI := interpolant_tsupport_subset (rawDyadic R j) f K hj hK
    have hi : fderiv ℝ (interpolant (rawDyadic R j).mesh f) x=0 :=
      fderiv_of_notMem_tsupport ℝ (fun h => hxK (hI h))
    have hf₀ : fderiv ℝ f x=0 := fderiv_of_notMem_tsupport ℝ (fun h => hxK (hfK h))
    simp only [nodalDerivativeError,hi,hf₀,sub_self,norm_zero,
      zero_pow (by decide : 2≠0),ENNReal.ofReal_zero]
    exact bot_le

/-- The dominating function is one constant on one fixed compact set,
not a sum paying that volume once per cell. -/
theorem rawDyadic_derivativeError_domination (hd : 0 < d) (R : FixedRealization D)
    (f : E d → ℝ) {L : ℝ≥0} (hf : LipschitzWith L f)
    (K : Set (E d)) (hK : IsClosed K) (hKD : K ⊆ (D : Set (E d)))
    (hfK : tsupport f ⊆ K)
    (hstar : ∀ᶠ j in atTop, ∀ (i : Fin (rawDyadic R j).mesh.n) (a : Fin (d+1)),
      f (physicalVertex (rawDyadic R j).mesh i a) ≠ 0 →
        ((rawDyadic R j).mesh.T i).cell ⊆ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j in atTop, ∀ᵐ x ∂volume,
      nodalDerivativeError (rawDyadic R j).mesh f x ≤
        K.indicator (fun _ => ENNReal.ofReal C) x := by
  obtain ⟨C,hC,hbound⟩ := rawDyadic_ae_fderiv_bound hd R f hf
  refine ⟨(C+(L : ℝ))^2,sq_nonneg _,?_⟩
  filter_upwards [hstar] with j hj
  filter_upwards [hbound] with x hx
  by_cases hxK : x∈K
  · rw [Set.indicator_of_mem hxK]
    have hxD := subset_closure (hKD hxK)
    rw [(rawDyadic R j).mesh.cover] at hxD
    obtain ⟨i,hi⟩ := mem_iUnion.mp hxD
    apply ENNReal.ofReal_le_ofReal
    apply (sq_le_sq₀ (norm_nonneg _) (add_nonneg hC L.coe_nonneg)).mpr
    exact (norm_sub_le _ _).trans
      (add_le_add (hx j i hi) (norm_fderiv_le_of_lipschitz ℝ hf))
  · have hI := interpolant_tsupport_subset (rawDyadic R j) f K hj hK
    have hi : fderiv ℝ (interpolant (rawDyadic R j).mesh f) x=0 :=
      fderiv_of_notMem_tsupport ℝ (fun h => hxK (hI h))
    have hf₀ : fderiv ℝ f x=0 := fderiv_of_notMem_tsupport ℝ (fun h => hxK (hfK h))
    simp only [nodalDerivativeError,hi,hf₀,sub_self,norm_zero,
      zero_pow (by decide : 2≠0),ENNReal.ofReal_zero,Set.indicator_of_notMem hxK,le_refl]

theorem rawDyadic_derivativeEnergy_tendsto (hd : 0 < d) (R : FixedRealization D)
    (f : E d → ℝ) (hf : Differentiable ℝ f) {L : ℝ≥0} (hL : LipschitzWith L f)
    (K : Set (E d)) (hK : IsCompact K) (hKD : K ⊆ (D : Set (E d)))
    (hfK : tsupport f ⊆ K)
    (hstar : ∀ᶠ j in atTop, ∀ (i : Fin (rawDyadic R j).mesh.n) (a : Fin (d+1)),
      f (physicalVertex (rawDyadic R j).mesh i a) ≠ 0 →
        ((rawDyadic R j).mesh.T i).cell ⊆ K) :
    Tendsto (fun j => ∫⁻ x, nodalDerivativeError (rawDyadic R j).mesh f x)
      atTop (𝓝 0) := by
  obtain ⟨C,hC,hdom⟩ := rawDyadic_derivativeError_domination hd R f hL
    K hK.isClosed hKD hfK hstar
  have hfin : (∫⁻ x : E d, K.indicator (fun _ => ENNReal.ofReal C) x) ≠ ⊤ := by
    rw [lintegral_indicator hK.measurableSet,lintegral_const,Measure.restrict_apply_univ]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK.measure_lt_top.ne
  simpa only [lintegral_zero] using
    (tendsto_lintegral_filter_of_dominated_convergence
      (μ := volume) (l := atTop)
      (F := fun j x => nodalDerivativeError (rawDyadic R j).mesh f x)
      (f := fun _ => 0) (K.indicator (fun _ => ENNReal.ofReal C))
      (Eventually.of_forall (fun j => nodalDerivativeError_measurable _ _))
      hdom hfin (rawDyadic_ae_derivativeError_tendsto hd R f hf K hK.isClosed hKD hfK hstar))

/-- The value error uses only actual physical distances and one support
set, without chart derivatives or an artificial reference mesh scale. -/
theorem nodalValueError_le (R : FixedRealization D) (f : E d → ℝ)
    {L : ℝ≥0} (hf : LipschitzWith L f) (K : Set (E d))
    (hKD : K ⊆ (D : Set (E d))) (hfK : tsupport f ⊆ K)
    (hstar : ∀ (i : Fin R.mesh.n) (a : Fin (d+1)),
      f (physicalVertex R.mesh i a) ≠ 0 → (R.mesh.T i).cell ⊆ K)
    {H : ℝ} (hH : 0 ≤ H) (hdiam : ∀ i, diam (R.mesh.T i).cell ≤ H) :
    ∀ x, nodalValueError R.mesh f x ≤
      K.indicator (fun _ => ENNReal.ofReal (((L : ℝ)*H)^2)) x := by
  intro x
  by_cases hxK : x∈K
  · rw [Set.indicator_of_mem hxK]
    have hxD := subset_closure (hKD hxK)
    rw [R.mesh.cover] at hxD
    obtain ⟨i,hi⟩ := mem_iUnion.mp hxD
    apply ENNReal.ofReal_le_ofReal
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg L.coe_nonneg hH)).mpr
    rw [interpolant_on_cell R f i hi]
    exact (piece_value_error R.mesh i hf hi).trans
      (mul_le_mul_of_nonneg_left (hdiam i) L.coe_nonneg)
  · have hi := interpolant_zero_outside R f K hstar hxK
    have hf₀ : f x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hxK (hfK h))
    simp only [nodalValueError,hi,hf₀,Pi.zero_apply,sub_self,norm_zero,zero_pow (by decide : 2≠0),
      ENNReal.ofReal_zero,Set.indicator_of_notMem hxK,le_refl]

theorem rawDyadic_valueEnergy_tendsto (hd : 0 < d) (R : FixedRealization D)
    (f : E d → ℝ) {L : ℝ≥0} (hf : LipschitzWith L f)
    (K : Set (E d)) (hK : IsCompact K) (hKD : K ⊆ (D : Set (E d)))
    (hfK : tsupport f ⊆ K)
    (hstar : ∀ᶠ j in atTop, ∀ (i : Fin (rawDyadic R j).mesh.n) (a : Fin (d+1)),
      f (physicalVertex (rawDyadic R j).mesh i a) ≠ 0 →
        ((rawDyadic R j).mesh.T i).cell ⊆ K) :
    Tendsto (fun j => ∫⁻ x, nodalValueError (rawDyadic R j).mesh f x) atTop (𝓝 0) := by
  let H (j : ℕ) := (rawDyadic R j).mesh.maxDiameter
  have hsmall : Tendsto (fun j => ENNReal.ofReal (((L : ℝ)*H j)^2)*volume K)
      atTop (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal (((rawDyadic_maxDiameter_tendsto hd R).const_mul
      (L : ℝ)).pow 2)
    have h' := ENNReal.Tendsto.mul_const (b := volume K) h (Or.inr hK.measure_lt_top.ne)
    simpa only [mul_zero,zero_pow (by decide : 2≠0),ENNReal.ofReal_zero,zero_mul] using h'
  have hbound : ∀ᶠ j in atTop, (∫⁻ x, nodalValueError (rawDyadic R j).mesh f x) ≤
      ENNReal.ofReal (((L : ℝ)*H j)^2)*volume K := by
    filter_upwards [hstar] with j hj
    have h := lintegral_mono (μ := volume) (nodalValueError_le (rawDyadic R j) f hf K hKD hfK hj
      (FixedChart.diameters_pos hd (rawDyadic R j).mesh).2.le
      (cell_diameter_le_maximum (rawDyadic R j).mesh))
    simpa only [lintegral_indicator hK.measurableSet,lintegral_const,
      Measure.restrict_apply_univ] using h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsmall
    (Eventually.of_forall (fun _ => bot_le)) hbound

theorem rawDyadic_errorEnergy_tendsto (hd : 0 < d) (R : FixedRealization D)
    (φ : TestFunction D ℝ ⊤) :
    Tendsto (fun j => nodalErrorEnergy (rawDyadic R j).mesh φ) atTop (𝓝 0) := by
  obtain ⟨δ,hδ,hK,hKD⟩ := compact_test_support_enlargement D φ
  let K := cthickening δ (tsupport (φ : E d → ℝ))
  have hφK : tsupport (φ : E d → ℝ) ⊆ K := self_subset_cthickening _
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    φ.hasCompactSupport φ.contDiff (by simp)
  have hstar : ∀ᶠ j in atTop, ∀ (i : Fin (rawDyadic R j).mesh.n) (a : Fin (d+1)),
      φ (physicalVertex (rawDyadic R j).mesh i a) ≠ 0 →
        ((rawDyadic R j).mesh.T i).cell ⊆ K := by
    filter_upwards [(rawDyadic_maxDiameter_tendsto hd R).eventually (gt_mem_nhds hδ)] with j hj
    exact fun i a ha => active_cell_subset_thickening (rawDyadic R j).mesh φ hj.le i a ha
  have hv := rawDyadic_valueEnergy_tendsto hd R φ hL K hK hKD hφK hstar
  have hg := rawDyadic_derivativeEnergy_tendsto hd R φ
    (φ.contDiff.differentiable (by simp)) hL K hK hKD hφK hstar
  simpa only [nodalErrorEnergy,zero_add] using hv.add hg

/-- The actual H01 representative identities are passed to the shared
low-level integrable-square bound. Gradient and derivative errors have
exactly the same norm through the Euclidean Riesz isometry. -/
theorem nodal_H01_error_le_energy (M : MappedMesh D) (φ : TestFunction D ℝ ⊤)
    (u : (M.pkStage 1).V)
    (hu : (H01_value D u.val : E d → ℝ) =ᵐ[volume] interpolant M φ)
    (hDu : (H01_gradient D u.val : E d → E d) =ᵐ[volume]
      gradient (interpolant M φ)) :
    ENNReal.ofReal (‖H01_test D φ-(show H01 D from u.val)‖^2) ≤ nodalErrorEnergy M φ := by
  simpa only [nodalErrorEnergy,nodalValueError,nodalDerivativeError,
    gradient,← map_sub,LinearIsometryEquiv.norm_map] using
      H01_error_le_representative_energy φ u.val (interpolant M φ) hu hDu

/-- Complete all-later H01 approximation on the literal canonical
fixed-chart dyadic hierarchy, for every full degree k >= 1. -/
theorem dyadic_allLater_H01Approximation (hd : 0 < d) (R : FixedRealization D)
    (k : ℕ) (hk : 1 ≤ k) :
    ∀ u : H01 D, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      ∃ v : ((dyadicMesh R j).pkStage k).V, ‖u-(show H01 D from v.val)‖ < ε := by
  apply allLater_H01Approximation_of_tests D (fun j => ((dyadicMesh R j).pkStage k).V)
  intro φ ε hε
  obtain ⟨δ,hδ,hK,hKD⟩ := compact_test_support_enlargement D φ
  let K := cthickening δ (tsupport (φ : E d → ℝ))
  have hεsq : (0 : ℝ≥0∞)<ENNReal.ofReal (ε^2) :=
    ENNReal.ofReal_pos.mpr (sq_pos_of_pos hε)
  filter_upwards [(rawDyadic_maxDiameter_tendsto hd R).eventually (gt_mem_nhds hδ),
    (rawDyadic_errorEnergy_tendsto hd R φ).eventually (gt_mem_nhds hεsq)] with j hj herror
  have hstar : ∀ (i : Fin (rawDyadic R j).mesh.n) (a : Fin (d+1)),
      φ (physicalVertex (rawDyadic R j).mesh i a) ≠ 0 → ((rawDyadic R j).mesh.T i).cell ⊆ K :=
    fun i a ha => active_cell_subset_thickening (rawDyadic R j).mesh φ hj.le i a ha
  obtain ⟨u,hu,hDu⟩ := exists_fullMappedPk_interpolant (rawDyadic R j) φ K hstar
    1 le_rfl hK hKD
  let v : ((dyadicMesh R j).pkStage k).V :=
    ⟨u.val,rawDyadic_fullSpace_le R k hk j u.property⟩
  refine ⟨v,?_⟩
  have hsquared : ENNReal.ofReal (‖H01_test D φ-(show H01 D from u.val)‖^2) < ENNReal.ofReal (ε^2) :=
    (nodal_H01_error_le_energy (rawDyadic R j).mesh φ u hu hDu).trans_lt herror
  have hreal : ‖H01_test D φ-(show H01 D from u.val)‖^2 < ε^2 :=
    (ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hε)).mp hsquared
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hreal

/-- Any actual family refining cofinally late levels of this same fixed
hierarchy inherits its all-later approximation. The input is the full
geometric subdivision witness, not an approximation conclusion. This
consumer does not produce an instability family or its subdivisions. -/
theorem allLater_H01Approximation_of_dyadic_subdivision
    (hd : 0 < d) (R : FixedRealization D) (k : ℕ) (hk : 1 ≤ k)
    (M : ℕ → MappedMesh D) (level : ℕ → ℕ)
    (hlevel : Tendsto level atTop atTop)
    (refinement : ∀ j, MappedSubdivision (fun _ => k) (dyadicMesh R (level j)).T
      (fun _ => k) (M j).T) :
    ∀ u : H01 D, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      ∃ v : ((M j).pkStage k).V, ‖u-(show H01 D from v.val)‖ < ε := by
  intro u ε hε
  filter_upwards [hlevel.eventually (dyadic_allLater_H01Approximation hd R k hk u ε hε)]
    with j hj
  obtain ⟨v,hv⟩ := hj
  exact ⟨⟨v.val,(refinement j).fullSpace_le D v.property⟩,hv⟩

end RitzPk.Completion.Geometry.FixedGrid
