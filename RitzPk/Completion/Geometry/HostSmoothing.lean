import RitzMain.Realization.CompactLipschitzH01
import RitzPk.Certificates.PhysicalProfiles

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev LipschitzMollification
open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Convolution Distributions Topology

variable {d : ℕ}

/-- Positivity and mass one of the actual mollifier preserve the scalar
bound. Neither a later division by the achieved supremum nor an unknown
normalization factor is used. -/
theorem normed_mollification_abs_le {f : E d → ℝ} {B : ℝ}
    (hB : ∀ x, |f x| ≤ B) (φ : ContDiffBump (0 : E d)) (x : E d) :
    |(f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] φ.normed volume) x| ≤ B := by
  rw [scalar_convolution_flip,convolution_lsmul_swap,← Real.norm_eq_abs]
  have hi : Integrable (fun y : E d => φ.normed volume (x-y) * B) volume := by
    apply Integrable.mul_const
    exact (integrable_comp_sub_left (φ.normed volume) x).mpr φ.integrable_normed
  calc
    _ ≤ ∫ y : E d, φ.normed volume (x-y) * B := by
      apply norm_integral_le_of_norm_le hi
      exact Eventually.of_forall (fun y => by
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (φ.nonneg_normed _),
          Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hB y) (φ.nonneg_normed _))
    _ = B := by
      rw [integral_mul_const,integral_sub_left_eq_self,φ.integral_normed,one_mul]

private def sourceMollifier (d n : ℕ) : ContDiffBump (0 : E d) :=
  ⟨(1 / ((n : ℝ)+1))/2,1 / ((n : ℝ)+1),by positivity,
    half_lt_self (by positivity)⟩

private theorem sourceMollifier_tendsto (d : ℕ) :
    Tendsto (fun n => (sourceMollifier d n).rOut) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private theorem sourceMollifier_ratio (d n : ℕ) :
    (sourceMollifier d n).rOut ≤ 2*(sourceMollifier d n).rIn := by
  simp only [sourceMollifier]
  linarith

private theorem gradient_zero_off_support {f : E d → ℝ} {x : E d}
    (hx : x ∉ tsupport f) : gradient f x=0 := by
  simp only [gradient,fderiv_of_notMem_tsupport ℝ hx,map_zero]

/-- Actual globally bounded smooth approximation with the entire
support inside the prescribed open set and global squared H1 error. -/
theorem exists_bounded_testFunction_global_H1_error_lt
    {f : E d → ℝ} {C : ℝ≥0} (hf : LipschitzWith C f)
    (hs : HasCompactSupport f) (Ω : TopologicalSpace.Opens (E d))
    (hin : tsupport f ⊆ (Ω : Set (E d))) {B ε : ℝ}
    (hB : ∀ x, |f x| ≤ B) (hε : 0 < ε) :
    ∃ ψ : TestFunction Ω ℝ ⊤,
      (∀ x, |ψ x| ≤ B) ∧
      (∫ x : E d, ‖ψ x-f x‖^2) +
        (∫ x : E d, ‖gradient ψ x-gradient f x‖^2) < ε := by
  obtain ⟨a,ha,hinside⟩ := hs.isCompact.exists_cthickening_subset_open Ω.isOpen hin
  obtain ⟨b,hb,hcompact⟩ := hs.isCompact.exists_isCompact_cthickening
  let δ := min a b
  let K := cthickening δ (tsupport f)
  have hδ : 0 < δ := lt_min ha hb
  have hKcomp : IsCompact K :=
    hcompact.of_isClosed_subset isClosed_cthickening (cthickening_mono (min_le_right _ _) _)
  have hKsub : K ⊆ (Ω : Set (E d)) :=
    (cthickening_mono (min_le_left _ _) _).trans hinside
  have hfK : tsupport f ⊆ K := self_subset_cthickening _
  have herr := tendsto_integral_H1_error hf hs hKcomp.measure_lt_top
    (sourceMollifier_tendsto d) (Eventually.of_forall (sourceMollifier_ratio d))
  have hsupport : ∀ᶠ n : ℕ in atTop,
      tsupport (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
        (sourceMollifier d n).normed volume) ⊆ K := by
    filter_upwards [(sourceMollifier_tendsto d).eventually (gt_mem_nhds hδ)] with n hn
    exact tsupport_compactMollification_subset (sourceMollifier d n) hn.le
  obtain ⟨n,hnK,hn⟩ := (hsupport.and (herr.eventually (gt_mem_nhds hε))).exists
  let u := f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (sourceMollifier d n).normed volume
  obtain ⟨hsmooth,hcs⟩ := compact_smooth_convolution hf hs
    ((sourceMollifier d n).contDiff_normed (μ := volume) (n := (⊤ : ℕ∞)))
    ((sourceMollifier d n).hasCompactSupport_normed (μ := volume))
  let ψ : TestFunction Ω ℝ ⊤ := ⟨u,hsmooth,hcs,hnK.trans hKsub⟩
  have hv : (∫ x in K, ‖u x-f x‖^2) = ∫ x : E d, ‖u x-f x‖^2 := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hu : u x=0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hnK h))
    have hf₀ : f x=0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hfK h))
    simp [hu,hf₀]
  have hg : (∫ x in K, ‖gradient u x-gradient f x‖^2) =
      ∫ x : E d, ‖gradient u x-gradient f x‖^2 := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [gradient_zero_off_support (fun h => hx (hnK h)),
      gradient_zero_off_support (fun h => hx (hfK h))]
    simp
  change (∫ x in K, ‖u x-f x‖^2) +
    (∫ x in K, ‖gradient u x-gradient f x‖^2) < ε at hn
  rw [hv,hg] at hn
  exact ⟨ψ,normed_mollification_abs_le hB (sourceMollifier d n),hn⟩

/-- The actual H01 element of the Lipschitz source, with the protected
P1 value-gradient construction. -/
def compactSourceH01 {f : E d → ℝ} {C : ℝ≥0} (hf : LipschitzWith C f)
    (hs : HasCompactSupport f) (Ω : TopologicalSpace.Opens (E d))
    (hin : tsupport f ⊆ (Ω : Set (E d))) : H01 Ω :=
  ⟨compactLipschitzGraph hf hs,compactLipschitzGraph_mem_H01 hf hs Ω hin⟩

/-- Smoothing against one actual finite-energy dual. The source's
pointwise bound is unchanged and the gradient budget loses at most δ. -/
theorem exists_bounded_testFunction_pairing
    {f : E d → ℝ} {C : ℝ≥0} (hf : LipschitzWith C f)
    (hs : HasCompactSupport f) (Ω : TopologicalSpace.Opens (E d))
    (hin : tsupport f ⊆ (Ω : Set (E d))) {B δ : ℝ}
    (hB : ∀ x, |f x| ≤ B) (hδ : 0 < δ) (z : H01 Ω) :
    ∃ ψ : TestFunction Ω ℝ ⊤,
      (∀ x, |ψ x| ≤ B) ∧
      ‖H01_gradient Ω (H01_test Ω ψ)‖ ≤
        ‖H01_gradient Ω (compactSourceH01 hf hs Ω hin)‖+δ ∧
      |H01_dirichlet Ω (H01_test Ω ψ) z -
        H01_dirichlet Ω (compactSourceH01 hf hs Ω hin) z| ≤
        δ*‖H01_gradient Ω z‖ := by
  obtain ⟨ψ,hψB,hψ⟩ := exists_bounded_testFunction_global_H1_error_lt
    hf hs Ω hin hB (sq_pos_of_pos hδ)
  have hg := norm_toLp_two_sq_eq_integral ((test_memLp_gradient Ω ψ).sub
    (RitzMain.Analysis.WeakGradient.compact_lipschitz_memLp_gradient hf hs 2))
  rw [MemLp.toLp_sub (test_memLp_gradient Ω ψ)
    (RitzMain.Analysis.WeakGradient.compact_lipschitz_memLp_gradient hf hs 2)] at hg
  have hg' : ‖H01_gradient Ω (H01_test Ω ψ) -
      H01_gradient Ω (compactSourceH01 hf hs Ω hin)‖^2 =
      ∫ x : E d, ‖gradient ψ x-gradient f x‖^2 := hg
  have hv0 : 0 ≤ ∫ x : E d, ‖ψ x-f x‖^2 :=
    integral_nonneg (fun _ => sq_nonneg _)
  have hnorm : ‖H01_gradient Ω (H01_test Ω ψ) -
      H01_gradient Ω (compactSourceH01 hf hs Ω hin)‖ < δ := by
    apply (sq_lt_sq₀ (norm_nonneg _) hδ.le).mp
    rw [hg']
    linarith
  refine ⟨ψ,hψB,?_,?_⟩
  · have hn := norm_add_le
      (H01_gradient Ω (H01_test Ω ψ) -
        H01_gradient Ω (compactSourceH01 hf hs Ω hin))
      (H01_gradient Ω (compactSourceH01 hf hs Ω hin))
    rw [sub_add_cancel] at hn
    linarith
  · change |inner ℝ (H01_gradient Ω (H01_test Ω ψ)) (H01_gradient Ω z) -
      inner ℝ (H01_gradient Ω (compactSourceH01 hf hs Ω hin)) (H01_gradient Ω z)| ≤ _
    rw [← inner_sub_left]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hnorm.le (norm_nonneg _))

/-- An arbitrary prescribed signal loss is paid by choosing the
mollifier after the actual dual. The additive source energy cost is one,
independently of that dual. -/
theorem exists_bounded_testFunction_signal_loss
    {f : E d → ℝ} {C : ℝ≥0} (hf : LipschitzWith C f)
    (hs : HasCompactSupport f) (Ω : TopologicalSpace.Opens (E d))
    (hin : tsupport f ⊆ (Ω : Set (E d))) {B ε : ℝ}
    (hB : ∀ x, |f x| ≤ B) (hε : 0 < ε) (z : H01 Ω) :
    ∃ ψ : TestFunction Ω ℝ ⊤,
      (∀ x, |ψ x| ≤ B) ∧
      ‖H01_gradient Ω (H01_test Ω ψ)‖ ≤
        ‖H01_gradient Ω (compactSourceH01 hf hs Ω hin)‖+1 ∧
      |H01_dirichlet Ω (H01_test Ω ψ) z -
        H01_dirichlet Ω (compactSourceH01 hf hs Ω hin) z| < ε := by
  let δ := min 1 (ε/(‖H01_gradient Ω z‖+1))
  have hz : 0 < ‖H01_gradient Ω z‖+1 := by positivity
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε hz)
  obtain ⟨ψ,hb,he,ha⟩ := exists_bounded_testFunction_pairing hf hs Ω hin hB hδ z
  have hδbound : δ*(‖H01_gradient Ω z‖+1) ≤ ε :=
    (le_div_iff₀ hz).mp (min_le_right _ _)
  exact ⟨ψ,hb,he.trans (add_le_add le_rfl (min_le_left _ _)),
    ha.trans_lt (by nlinarith)⟩

end RitzPk.Completion.Geometry.Host
