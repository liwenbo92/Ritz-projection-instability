import RitzMain.Analysis.L2WeakGradient
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
Actual compactly supported Lipschitz mollification in finite Euclidean
dimension. The classical derivative commutes with convolution by the
genuine weak integration identity. Dominated convergence controls the
squared H¹ error on each set of finite measure.

The proofs adapt the immutable planar Ritz71 Core SmoothConvolution and
Mollification modules (see the bound receiving record). The analytic
arguments use only the dimension-independent Lipschitz weak gradient and
Mathlib convolution.
-/

set_option autoImplicit false
noncomputable section

namespace RitzMain.Analysis.Sobolev.LipschitzMollification
variable {d : ℕ}

open MeasureTheory
open scoped Distributions NNReal ENNReal Convolution

/-- Integration by parts against a reflected and translated smooth kernel. -/
theorem integral_fderiv_kernel {f ψ : (E d) → ℝ} {C : ℝ≥0}
    (hf : LipschitzWith C f) (hψ : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ) (hsψ : HasCompactSupport ψ)
    (x v : (E d)) :
    (∫ t : (E d), f t * fderiv ℝ ψ (x - t) v) =
      ∫ t : (E d), fderiv ℝ f t v * ψ (x - t) := by
  let φ : TestFunction (⊤ : TopologicalSpace.Opens (E d)) ℝ ⊤ :=
    ⟨(fun t => ψ (x - t)), hψ.comp (contDiff_const.sub contDiff_id),
      hsψ.comp_homeomorph (Homeomorph.subLeft x), Set.subset_univ _⟩
  have hd (t : (E d)) : fderiv ℝ φ t v = -(fderiv ℝ ψ (x - t) v) := by
    have he : (φ : (E d) → ℝ) = ψ ∘ (fun t => x - t) := rfl
    have hdsub : DifferentiableAt ℝ (fun z : (E d) => x - z) t :=
      ((differentiable_const x).sub differentiable_id).differentiableAt
    rw [he, fderiv_comp t (hψ.differentiable (by simp)).differentiableAt hdsub]
    have hs : HasFDerivAt (fun z : (E d) => x - z) (-ContinuousLinearMap.id ℝ (E d)) t := by
      simpa using! (hasFDerivAt_const x t).sub (hasFDerivAt_id t)
    rw [hs.fderiv]
    simp
  have h := WeakGradient.integral_fderiv_test hf ⊤ φ v
  simp_rw [hd, mul_neg, integral_neg] at h
  exact neg_injective h

/-- The actual Fréchet derivative of smooth convolution, expressed using the
weak derivative of f, rather than derivatives of the mollifier. -/
theorem fderiv_convolution_eq {f ψ : (E d) → ℝ} {C : ℝ≥0}
    (hf : LipschitzWith C f) (hψ : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ) (hsψ : HasCompactSupport ψ)
    (x v : (E d)) :
    fderiv ℝ (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] ψ) x v =
      ∫ t : (E d), fderiv ℝ f t v * ψ (x - t) := by
  have h1 : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
  have hd := hsψ.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    (hf.continuous.locallyIntegrable (μ := volume)) h1 x
  rw [hd.fderiv]
  change (∫ t : (E d), ((ContinuousLinearMap.mul ℝ ℝ).precompR (E d))
    (f t) (fderiv ℝ ψ (x - t))) v = _
  rw [ContinuousLinearMap.integral_apply]
  · exact integral_fderiv_kernel hf hψ hsψ x v
  · exact (hsψ.fderiv ℝ).convolutionExists_right
      ((ContinuousLinearMap.mul ℝ ℝ).precompR (E d)) (hf.continuous.locallyIntegrable (μ := volume))
      (h1.continuous_fderiv one_ne_zero) x

/-- Classical convolution supplies a genuine compactly supported smooth
function when the input and smooth kernel both have compact support. -/
theorem compact_smooth_convolution {f ψ : (E d) → ℝ} {C : ℝ≥0}
    (hf : LipschitzWith C f) (hsf : HasCompactSupport f)
    (hψ : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ) (hsψ : HasCompactSupport ψ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] ψ) ∧
    HasCompactSupport (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] ψ) := by
  exact ⟨hsψ.contDiff_convolution_right _ (hf.continuous.locallyIntegrable (μ := volume)) hψ,
    hsf.convolution _ hsψ⟩

/-- Vector-valued derivative coupling for mollification. Both sides use the
actual classical gradient; compact support of f supplies local integrability. -/
theorem gradient_convolution_eq {f ψ : (E d) → ℝ} {C : ℝ≥0}
    (hf : LipschitzWith C f) (hsf : HasCompactSupport f)
    (hψ : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ) (hsψ : HasCompactSupport ψ) (x : (E d)) :
    gradient (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] ψ) x =
      (ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] gradient f) x := by
  have hgi := (WeakGradient.compact_lipschitz_memLp_gradient hf hsf 2).locallyIntegrable (by norm_num)
  have hint := (hsψ.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
    hψ.continuous hgi x).integrable_swap
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left, fderiv_convolution_eq hf hψ hsψ, convolution_lsmul_swap]
  calc
    (∫ t : (E d), fderiv ℝ f t v * ψ (x - t)) =
        ∫ t : (E d), inner ℝ v (ψ (x - t) • gradient f t) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun t => by
        dsimp only
        rw [real_inner_smul_right, real_inner_comm (gradient f t) v, inner_gradient_left, mul_comm])
    _ = inner ℝ v (∫ t : (E d), ψ (x - t) • gradient f t) := integral_inner hint v
    _ = inner ℝ (∫ t : (E d), ψ (x - t) • gradient f t) v := real_inner_comm _ _

/-- Equality of the two standard scalar-convolution conventions used here and
by the normalized-bump approximation API. -/
theorem scalar_convolution_flip (f ψ : (E d) → ℝ) :
    (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] ψ) =
      (ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) := by
  funext x
  rw [convolution_def, convolution_lsmul_swap]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun t => mul_comm _ _)

theorem mollification_tendsto_function_and_gradient {f : (E d) → ℝ} {C : ℝ≥0}
    (hf : LipschitzWith C f) (hsf : HasCompactSupport f)
    {ι : Type*} {φ : ι → ContDiffBump (0 : (E d))} {l : Filter ι} {K : ℝ}
    (hr : Filter.Tendsto (fun i => (φ i).rOut) l (nhds 0))
    (hratio : ∀ᶠ i in l, (φ i).rOut ≤ K * (φ i).rIn) :
    (∀ x : (E d), Filter.Tendsto
      (fun i => (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (φ i).normed volume) x)
      l (nhds (f x))) ∧
    (∀ᵐ x : (E d), Filter.Tendsto
      (fun i => gradient (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (φ i).normed volume) x)
      l (nhds (gradient f x))) := by
  constructor
  · intro x
    simpa only [scalar_convolution_flip] using
      ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume) hr hf.continuous x
  · have hgi := (WeakGradient.compact_lipschitz_memLp_gradient hf hsf 2).locallyIntegrable (by norm_num)
    have h := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hr hratio hgi
    filter_upwards [h] with x hx
    simpa only [gradient_convolution_eq hf hsf (ContDiffBump.contDiff_normed _)
      (ContDiffBump.hasCompactSupport_normed _)] using hx

open MeasureTheory Filter
open scoped NNReal ENNReal Convolution

/-- A uniform bound for the mollification error, valid for vector-valued input. -/
theorem norm_mollification_sub_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {g : (E d) → F} {B : ℝ}
    (hg : AEStronglyMeasurable g volume) (hB : ∀ x, ‖g x‖ ≤ B)
    (φ : ContDiffBump (0 : (E d))) (x : (E d)) :
    ‖(φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x - g x‖ ≤ 2 * B := by
  rw [← dist_eq_norm]
  apply φ.dist_normed_convolution_le hg
  intro y hy
  calc
    dist (g y) (g x) ≤ ‖g y‖ + ‖g x‖ := by simpa only [dist_eq_norm] using norm_sub_le (g y) (g x)
    _ ≤ 2 * B := by linarith [hB y, hB x]

/-- Dominated convergence for the squared L² error of normalized mollification
on a set of finite measure. All measurability and domination hypotheses are
explicit and subsequently discharged for f and its weak gradient. -/
theorem tendsto_integral_sq_mollification_sub {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {g : (E d) → F} {B : ℝ}
    (hg : AEStronglyMeasurable g volume) (hB : ∀ x, ‖g x‖ ≤ B)
    {s : Set (E d)} (hs : volume s < ⊤)
    {φ : ℕ → ContDiffBump (0 : (E d))}
    (hconv : ∀ᵐ x : (E d), Tendsto
      (fun n => ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x)
      atTop (nhds (g x))) :
    Tendsto (fun n => ∫ x in s,
      ‖((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x - g x‖ ^ 2)
      atTop (nhds 0) := by
  letI : IsFiniteMeasure (volume.restrict s) := ⟨by simpa using hs⟩
  have hgLp : MemLp g ⊤ volume := memLp_top_of_bound hg B (Eventually.of_forall hB)
  have hlocal := hgLp.locallyIntegrable (by simp)
  have hc (n : ℕ) : Continuous
      ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) :=
    (φ n).hasCompactSupport_normed.continuous_convolution_left _
      ((φ n).contDiff_normed (n := (⊤ : ℕ∞))).continuous hlocal
  have hmeas (n : ℕ) : AEStronglyMeasurable
      (fun x => ‖((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x - g x‖ ^ 2)
      (volume.restrict s) :=
    (((hc n).aestronglyMeasurable.sub hg).norm.pow 2).restrict
  have hbound (n : ℕ) : ∀ᵐ x : (E d) ∂volume.restrict s,
      ‖‖((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x - g x‖ ^ 2‖ ≤ (2 * B) ^ 2 := by
    exact Eventually.of_forall (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_mollification_sub_le hg hB (φ n) x) 2)
  have hlim : ∀ᵐ x : (E d) ∂volume.restrict s, Tendsto
      (fun n => ‖((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x - g x‖ ^ 2)
      atTop (nhds (0 : ℝ)) := by
    filter_upwards [ae_restrict_of_ae hconv] with x hx
    simpa using ((hx.sub_const (g x)).norm.pow 2)
  simpa using tendsto_integral_of_dominated_convergence (fun _ : (E d) => (2 * B) ^ 2)
    hmeas (integrable_const _) hbound hlim

/-- The classical squared H¹ error of genuine compactly supported smooth
mollifications tends to zero on every set of finite Lebesgue measure. -/
theorem tendsto_integral_H1_error {f : (E d) → ℝ} {C : ℝ≥0}
    (hf : LipschitzWith C f) (hsf : HasCompactSupport f)
    {s : Set (E d)} (hs : volume s < ⊤)
    {φ : ℕ → ContDiffBump (0 : (E d))} {K : ℝ}
    (hr : Tendsto (fun n => (φ n).rOut) atTop (nhds 0))
    (hratio : ∀ᶠ n in atTop, (φ n).rOut ≤ K * (φ n).rIn) :
    Tendsto (fun n =>
      (∫ x in s, ‖(f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (φ n).normed volume) x - f x‖ ^ 2) +
      (∫ x in s, ‖gradient (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (φ n).normed volume) x - gradient f x‖ ^ 2))
      atTop (nhds 0) := by
  obtain ⟨B, hB⟩ := hf.continuous.bounded_above_of_compact_support hsf
  obtain ⟨hfun, hgrad⟩ := mollification_tendsto_function_and_gradient hf hsf hr hratio
  have ht1 := tendsto_integral_sq_mollification_sub hf.continuous.aestronglyMeasurable hB hs
    (Eventually.of_forall (fun x => by
      simpa only [scalar_convolution_flip] using hfun x))
  have hgradmeas := (WeakGradient.compact_lipschitz_memLp_gradient hf hsf 2).1
  have hgradB (x : (E d)) : ‖gradient f x‖ ≤ (C : ℝ) := by
    simpa only [gradient, LinearIsometryEquiv.norm_map] using norm_fderiv_le_of_lipschitz ℝ hf (x₀ := x)
  have hgrad_eq (n : ℕ) := gradient_convolution_eq hf hsf
    ((φ n).contDiff_normed (μ := volume) (n := (⊤ : ℕ∞))) ((φ n).hasCompactSupport_normed (μ := volume))
  have ht2 := tendsto_integral_sq_mollification_sub hgradmeas hgradB hs
    (by simpa only [hgrad_eq] using hgrad)
  simp_rw [hgrad_eq, scalar_convolution_flip]
  simpa only [zero_add] using ht1.add ht2

end RitzMain.Analysis.Sobolev.LipschitzMollification
