import RitzPk.Completion.Geometry.HostCompactTransport
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import RitzPk.Completion.Geometry.HostChangeVariables
import RitzPk.Completion.Geometry.HostMetricComparison
import RitzPk.Completion.Geometry.HostDifferenceBounds

/-!
# Actual nonlinear Dirichlet pairing of compact transported fields

The two H01 fields are the actual compact chart pushes. Their physical
pairing is localized by the actual source support, then transported by
the original nonlinear Jacobian on the actual reference set. The true
inverse derivatives appear in both gradient factors.

The weighted reference integrand is genuinely integrable: its restricted
measurability uses only the original forward map's continuity on its
cell, and its bound uses the actual derivative bounds and compact cell.
No totalized nonintegrable integral is used to claim a small error.

This is an analytic transport theorem. It does not construct a collar,
prove full-Pk membership on a completed mesh or pull back free probes.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter Metric
open scoped Classical NNReal ENNReal Topology

variable {d : ℕ}

def chartAdjointGradient (T : MappedCell d) (f : E d → ℝ) (y : E d) : E d :=
  (fderiv ℝ T.inverse (T.forward y)).adjoint (gradient f y)

def referenceCompactPair (T : MappedCell d) (f g : E d → ℝ) (y : E d) : ℝ :=
  |(fderiv ℝ T.forward y).det| *inner ℝ
    (chartAdjointGradient T f y) (chartAdjointGradient T g y)

theorem chartAdjointGradient_aemeasurable (T : MappedCell d) (f : E d → ℝ)
    {S : Set (E d)} (hS : MeasurableSet S) (hsub : S⊆T.refCell) :
    AEMeasurable (chartAdjointGradient T f) (volume.restrict S) := by
  have hG := (measurable_fderiv ℝ T.inverse).comp_aemeasurable
    ((T.forwardCont.mono hsub).aemeasurable (μ := volume) hS)
  have hAdj := ContinuousLinearMap.adjoint.continuous.measurable.comp_aemeasurable hG
  have he : Continuous (fun q : (E d →L[ℝ] E d) × E d => q.1 q.2) :=
    continuous_fst.clm_apply continuous_snd
  exact he.measurable.comp_aemeasurable
    (hAdj.prodMk (gradient_measurable f).aemeasurable)

theorem chartAdjointGradient_bound (T : MappedCell d) {L : ℝ}
    (hT : ClosedCellBiLipschitz T L) {f : E d → ℝ} {C : ℝ≥0}
    (hf : LipschitzWith C f) {y : E d} (hy : T.forward y∈interior T.cell) :
    ‖chartAdjointGradient T f y‖≤L*(C:ℝ) := by
  calc
    _≤‖(fderiv ℝ T.inverse (T.forward y)).adjoint‖*‖gradient f y‖ :=
      (fderiv ℝ T.inverse (T.forward y)).adjoint.le_opNorm _
    _=‖fderiv ℝ T.inverse (T.forward y)‖*‖gradient f y‖ := by
      rw [ContinuousLinearMap.adjoint.norm_map]
    _≤L*(C:ℝ) := mul_le_mul (inverse_fderiv_norm_le T hT hy)
      (gradient_lipschitz_bound hf y) (norm_nonneg _) hT.1.le

set_option maxHeartbeats 700000 in
/-- Actual integrability of the nonlinear reference coefficient
pairing, before performing any Bochner integral comparison. -/
theorem referenceCompactPair_integrable (T : MappedCell d) {L : ℝ}
    (hT : ClosedCellBiLipschitz T L)
    (hF : MapsTo T.forward (interior T.refCell) (interior T.cell))
    {f g : E d → ℝ} {C D : ℝ≥0} (hf : LipschitzWith C f) (hg : LipschitzWith D g)
    {S : Set (E d)} (hS : MeasurableSet S) (hsub : S⊆interior T.refCell) :
    IntegrableOn (referenceCompactPair T f g) S volume := by
  obtain ⟨J,hJ,hdet⟩ := exists_operatorDet_bound (d:=d) (max 1 L) (le_max_left _ _)
  have hfinite : volume S≠⊤ := ne_top_of_le_ne_top
    (chart_ref_compact T).measure_lt_top.ne (measure_mono (hsub.trans interior_subset))
  have hInner : AEMeasurable
      (fun y => inner ℝ (chartAdjointGradient T f y) (chartAdjointGradient T g y))
      (volume.restrict S) := by
    exact AEMeasurable.inner (𝕜 := ℝ)
      (chartAdjointGradient_aemeasurable T f hS (hsub.trans interior_subset))
      (chartAdjointGradient_aemeasurable T g hS (hsub.trans interior_subset))
  have hm : AEMeasurable (referenceCompactPair T f g) (volume.restrict S) :=
    ((continuous_abs.measurable.comp (ContinuousLinearMap.continuous_det.measurable.comp
      (measurable_fderiv ℝ T.forward))).aemeasurable).mul hInner
  have hi : IntegrableOn (fun _ : E d => J*((L*(C:ℝ))*(L*(D:ℝ)))) S volume :=
    integrableOn_const hfinite
  apply hi.mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem hS] with y hy
  have hDF : ‖fderiv ℝ T.forward y‖≤max 1 L :=
    (norm_fderiv_le_of_lipschitzOn ℝ (mem_interior_iff_mem_nhds.mp (hsub hy))
      (closedCell_forward_lipschitz T hT)).trans (le_max_right _ _)
  have hfg : ‖chartAdjointGradient T f y‖*‖chartAdjointGradient T g y‖≤
      (L*(C:ℝ))*(L*(D:ℝ)) :=
    mul_le_mul (chartAdjointGradient_bound T hT hf (hF (hsub hy)))
      (chartAdjointGradient_bound T hT hg (hF (hsub hy)))
      (norm_nonneg _) (mul_nonneg hT.1.le C.2)
  rw [referenceCompactPair,Real.norm_eq_abs,abs_mul,abs_abs]
  exact (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)).trans
    (mul_le_mul (hdet _ hDF) hfg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hJ.le)

theorem compactSourceH01_dirichlet_eq_integral
    {f g : E d → ℝ} {C D : ℝ≥0} (hf : LipschitzWith C f) (hg : LipschitzWith D g)
    (hsf : HasCompactSupport f) (hsg : HasCompactSupport g)
    (Ω : TopologicalSpace.Opens (E d))
    (hfin : tsupport f⊆(Ω : Set (E d))) (hgin : tsupport g⊆(Ω : Set (E d))) :
    H01_dirichlet Ω (compactSourceH01 hf hsf Ω hfin) (compactSourceH01 hg hsg Ω hgin)=
      ∫ x : E d, inner ℝ (gradient f x) (gradient g x) := by
  rw [H01_dirichlet_eq_integral]
  apply integral_congr_ae
  filter_upwards [compactSourceH01_gradient_ae hf hsf Ω hfin,
    compactSourceH01_gradient_ae hg hsg Ω hgin] with x hx hy
  rw [hx,hy]

/-- Actual reference form of the physical Dirichlet pairing. Only the
source support needs to lie in S; the full dual may occupy the rest of
the strict compact reference patch. -/
theorem compactChartH01_dirichlet_reference
    (T : MappedCell d) {L : ℝ} (hT : ClosedCellBiLipschitz T L)
    (hConvex : Convex ℝ T.refCell)
    (hF : MapsTo T.forward (interior T.refCell) (interior T.cell))
    {S : Set (E d)} (hS : IsOpen S) (hsub : S⊆interior T.refCell)
    {f g : E d → ℝ} {C D : ℝ≥0} (hf : LipschitzWith C f) (hg : LipschitzWith D g)
    (hsf : HasCompactSupport f) (hsg : HasCompactSupport g)
    (hfin : tsupport f⊆S) (hgin : tsupport g⊆interior T.refCell)
    (Ω : TopologicalSpace.Opens (E d)) (hΩ : interior T.cell⊆(Ω : Set (E d))) :
    IntegrableOn (referenceCompactPair T f g) S volume ∧
      H01_dirichlet Ω
        (compactChartH01 T hT hF hf hsf (hfin.trans hsub) Ω hΩ)
        (compactChartH01 T hT hF hg hsg hgin Ω hΩ)=
        ∫ y in S, referenceCompactPair T f g y := by
  refine ⟨referenceCompactPair_integrable T hT hF hf hg hS.measurableSet hsub,?_⟩
  have hfp := compactChartPush_lipschitz T hT hF hf (hfin.trans hsub)
  have hgp := compactChartPush_lipschitz T hT hF hg hgin
  have hfs := compactChartPush_compact T hsf (hfin.trans hsub)
  have hgs := compactChartPush_compact T hsg hgin
  have hfΩ := (compactChartPush_support_interior T hF hsf (hfin.trans hsub)).trans hΩ
  have hgΩ := (compactChartPush_support_interior T hF hsg hgin).trans hΩ
  have hfSupport : tsupport (compactChartPush T f)⊆T.forward '' S :=
    (compactChartPush_support T hsf (hfin.trans hsub)).trans (image_mono hfin)
  have hrestricted : (∫ x in T.forward '' S,
      inner ℝ (gradient (compactChartPush T f) x) (gradient (compactChartPush T g) x))=
      ∫ x : E d, inner ℝ (gradient (compactChartPush T f) x)
        (gradient (compactChartPush T g) x) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hz : gradient (compactChartPush T f) x=0 := by
      simp only [gradient,fderiv_of_notMem_tsupport ℝ (fun hs => hx (hfSupport hs)),map_zero]
    rw [hz,inner_zero_left]
  have hfpull := (closedCell_ae_forward T hT (ae_restrict_of_ae
    ((ae_restrict_iff' isOpen_interior.measurableSet).mp
      (compactChartPush_gradient_ae T hT hf)))).filter_mono
        (ae_mono (Measure.restrict_mono_set volume (hsub.trans interior_subset)))
  have hgpull := (closedCell_ae_forward T hT (ae_restrict_of_ae
    ((ae_restrict_iff' isOpen_interior.measurableSet).mp
      (compactChartPush_gradient_ae T hT hg)))).filter_mono
        (ae_mono (Measure.restrict_mono_set volume (hsub.trans interior_subset)))
  calc
    _=∫ x : E d, inner ℝ (gradient (compactChartPush T f) x)
        (gradient (compactChartPush T g) x) :=
      compactSourceH01_dirichlet_eq_integral hfp hgp hfs hgs Ω hfΩ hgΩ
    _=∫ x in T.forward '' S,
        inner ℝ (gradient (compactChartPush T f) x) (gradient (compactChartPush T g) x) :=
      hrestricted.symm
    _=∫ y in S, |(fderiv ℝ T.forward y).det| •
        inner ℝ (gradient (compactChartPush T f) (T.forward y))
          (gradient (compactChartPush T g) (T.forward y)) :=
      closedCell_integral_image T hT hConvex hS.measurableSet (hsub.trans interior_subset) _
    _=_ := by
      apply integral_congr_ae
      filter_upwards [hfpull,hgpull,ae_restrict_mem hS.measurableSet] with y hfy hgy hy
      rw [hfy (hF (hsub hy)),hgy (hF (hsub hy)),
        T.leftInverse (interior_subset (hsub hy)),smul_eq_mul]
      rfl

end RitzPk.Completion.Geometry.Host
