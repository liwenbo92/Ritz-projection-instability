import RitzPk.Completion.Geometry.HostProbeRestriction
import RitzPk.Completion.Core.CompatibleNodalError
import RitzMain.Analysis.LipschitzWeakGradient
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.LocallyIntegrable

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter
open scoped ENNReal NNReal Distributions Topology

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}

private theorem zeroExtended_probe_test {M : MappedMesh D}
    {degree : Fin M.n → ℕ} (v : FreeMappedProbe M degree)
    (φ : TestFunction D ℝ ⊤) (a : E d) :
    (∫ x : E d, zeroExtendL2 (D : Set (E d)) D.isOpen.measurableSet v.value x *
      fderiv ℝ (φ : E d → ℝ) x a) =
    -(∫ x : E d, inner ℝ
      (zeroExtendL2 (D : Set (E d)) D.isOpen.measurableSet v.gradient x) a * φ x) := by
  have hleft : (∫ x : E d,
      zeroExtendL2 (D : Set (E d)) D.isOpen.measurableSet v.value x *
        fderiv ℝ (φ : E d → ℝ) x a) =
      ∫ x in (D : Set (E d)), v.value x*fderiv ℝ (φ : E d → ℝ) x a := by
    rw [← integral_indicator D.isOpen.measurableSet]
    apply integral_congr_ae
    filter_upwards [zeroExtendL2_coeFn (D : Set (E d)) D.isOpen.measurableSet v.value]
      with x hx
    rw [hx]
    by_cases hxD : x ∈ (D : Set (E d))
    · simp only [indicator_of_mem hxD]
    · simp only [indicator_of_notMem hxD,zero_mul]
  have hright : (∫ x : E d, inner ℝ
      (zeroExtendL2 (D : Set (E d)) D.isOpen.measurableSet v.gradient x) a*φ x) =
      ∫ x in (D : Set (E d)), inner ℝ (v.gradient x) a*φ x := by
    rw [← integral_indicator D.isOpen.measurableSet]
    apply integral_congr_ae
    filter_upwards [zeroExtendL2_coeFn (D : Set (E d)) D.isOpen.measurableSet v.gradient]
      with x hx
    rw [hx]
    by_cases hxD : x ∈ (D : Set (E d))
    · simp only [indicator_of_mem hxD]
    · simp only [indicator_of_notMem hxD,inner_zero_left,zero_mul]
  rw [hleft,hright]
  exact v.weak φ a

/-- Scalar Lipschitz representatives determine the actual free weak
gradient locally. No zero boundary trace is imposed on the probe. -/
theorem freeProbe_gradient_eq_lipschitz_on {M : MappedMesh D}
    {degree : Fin M.n → ℕ} (v : FreeMappedProbe M degree)
    {U : Set (E d)} (hU : IsOpen U) (hUD : U ⊆ (D : Set (E d)))
    {f : E d → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f)
    (hvalue : v.value =ᵐ[volume.restrict U] f) :
    v.gradient =ᵐ[volume.restrict U] gradient f := by
  let q := zeroExtendL2 (D : Set (E d)) D.isOpen.measurableSet v.value
  let G := zeroExtendL2 (D : Set (E d)) D.isOpen.measurableSet v.gradient
  have hGloc : LocallyIntegrable (G : E d → E d) volume :=
    (Lp.memLp G).locallyIntegrable (by norm_num)
  have hfm : Measurable (gradient f) :=
    (InnerProductSpace.toDual ℝ (E d)).symm.continuous.measurable.comp
      (measurable_fderiv ℝ f)
  have hfloc : LocallyIntegrable (gradient f) volume := by
    apply (locallyIntegrable_const (μ := (volume : Measure (E d))) (L : ℝ)).mono
      hfm.aestronglyMeasurable
    exact Eventually.of_forall (fun x => by
      simpa only [gradient,LinearIsometryEquiv.norm_map,Real.norm_eq_abs,
        abs_of_nonneg L.coe_nonneg] using norm_fderiv_le_of_lipschitz ℝ hf (x₀ := x))
  have hq : (q : E d → ℝ) =ᵐ[volume.restrict U] f := by
    filter_upwards [ae_restrict_of_ae
      (zeroExtendL2_coeFn (D : Set (E d)) D.isOpen.measurableSet v.value),
      ae_restrict_mem hU.measurableSet,hvalue] with x hx hxU hv
    exact (hx.trans (indicator_of_mem (hUD hxU) _)).trans hv
  have hzero : ∀ᵐ x ∂(volume : Measure (E d)), x∈U → G x-gradient f x=0 := by
    apply hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hGloc.sub hfloc).locallyIntegrableOn U)
    intro ψ hψ hψc hψU
    let φ : TestFunction D ℝ ⊤ := ⟨ψ,hψ,hψc,hψU.trans hUD⟩
    have hGi : Integrable (fun x : E d => ψ x • G x) volume :=
      hGloc.integrable_smul_left_of_hasCompactSupport hψ.continuous hψc
    have hfi : Integrable (fun x : E d => ψ x • gradient f x) volume :=
      hfloc.integrable_smul_left_of_hasCompactSupport hψ.continuous hψc
    have he : (∫ x : E d, ψ x • G x)=∫ x : E d, ψ x • gradient f x := by
      apply ext_inner_left ℝ
      intro a
      rw [← integral_inner hGi a,← integral_inner hfi a]
      have hv := zeroExtended_probe_test v φ a
      have hfweak := RitzMain.Analysis.WeakGradient.integral_gradient_test hf D φ a
      have hleft : (∫ x : E d, q x*fderiv ℝ ψ x a)=
          ∫ x : E d, f x*fderiv ℝ ψ x a := by
        apply integral_congr_ae
        filter_upwards [(ae_restrict_iff' hU.measurableSet).mp hq] with x hx
        by_cases hxU : x∈U
        · rw [hx hxU]
        · rw [fderiv_of_notMem_tsupport ℝ (fun h => hxU (hψU h))]
          simp only [ContinuousLinearMap.zero_apply,mul_zero]
      change (∫ x : E d, q x*fderiv ℝ ψ x a)=
        -(∫ x : E d, inner ℝ (G x) a*ψ x) at hv
      change (∫ x : E d, f x*fderiv ℝ ψ x a)=
        -(∫ x : E d, inner ℝ (gradient f x) a*ψ x) at hfweak
      have hi : (∫ x : E d, inner ℝ (G x) a*ψ x)=
          ∫ x : E d, inner ℝ (gradient f x) a*ψ x := by
        rw [hleft] at hv
        linarith
      simpa only [real_inner_smul_right,real_inner_comm a,mul_comm] using hi
    change (∫ x : E d, ψ x • (G x - gradient f x)) = 0
    simp_rw [smul_sub]
    rw [integral_sub hGi hfi,he,sub_self]
  apply (ae_restrict_iff' hU.measurableSet).mpr
  filter_upwards [hzero,
    zeroExtendL2_coeFn (D : Set (E d)) D.isOpen.measurableSet v.gradient] with x hx hG hxU
  have he := sub_eq_zero.mp (hx hxU)
  change G x=(D : Set (E d)).indicator (v.gradient : E d → E d) x at hG
  rw [hG,indicator_of_mem (hUD hxU)] at he
  exact he

/-- Whole-cell scalar Lipschitz control bounds the genuine probe
gradient. A real extension is used only to invoke local uniqueness;
all asserted values and gradients remain those of the original probe. -/
theorem freeProbe_gradient_le_of_cell_lipschitz (R : FixedRealization D)
    (degree : Fin R.mesh.n → ℕ) (v : FreeMappedProbe R.mesh degree)
    (i : Fin R.mesh.n) {f : E d → ℝ} {L : ℝ≥0}
    (hf : LipschitzOnWith L f (R.mesh.T i).cell)
    (hvalue : v.value =ᵐ[volume.restrict ((R.mesh.T i).cell∩(D : Set (E d)))] f) :
    ∀ᵐ x ∂volume.restrict (R.mesh.T i).cell, ‖v.gradient x‖≤(L : ℝ) := by
  obtain ⟨g,hg,he⟩ := hf.extend_real
  have hv : v.value =ᵐ[volume.restrict (interior (R.mesh.T i).cell)] g := by
    have hsub : interior (R.mesh.T i).cell ⊆ (R.mesh.T i).cell∩(D : Set (E d)) :=
      fun x hx => ⟨interior_subset hx,R.mesh.interiorsFit i hx⟩
    filter_upwards [hvalue.filter_mono (ae_mono (Measure.restrict_mono_set volume hsub)),
      ae_restrict_mem isOpen_interior.measurableSet] with x hx hxU
    exact hx.trans (he (interior_subset hxU))
  have hgrad := freeProbe_gradient_eq_lipschitz_on v isOpen_interior
    (R.mesh.interiorsFit i) hg hv
  have hgrad' := (ae_restrict_iff' isOpen_interior.measurableSet).mp hgrad
  filter_upwards [ae_restrict_of_ae hgrad',CompatibleNodal.ae_cell_interior R i]
    with x hx hxint
  rw [hx hxint]
  simpa only [gradient,LinearIsometryEquiv.norm_map] using
    norm_fderiv_le_of_lipschitz ℝ hg (x₀ := x)

end RitzPk.Completion.Geometry.Host
