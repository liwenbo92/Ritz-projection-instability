import RitzPk.Completion.Public.WeakHessianData
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter
open scoped NNReal ENNReal Topology Distributions

variable {d : ℕ} {U : TopologicalSpace.Opens (E d)} {K : ℝ≥0}

namespace WeakSecond

set_option maxHeartbeats 1000000 in
/-- A global scalar extension introduces no boundary term since every
test is supported strictly inside the given open set. -/
theorem test {F : E d → E d →L[ℝ] E d}
    (hF : LipschitzOnWith K F (U : Set (E d)))
    (hd : ∀ᵐ x ∂volume.restrict (U : Set (E d)), HasFDerivAt F (fderiv ℝ F x) x)
    (L : (E d →L[ℝ] E d) →L[ℝ] ℝ) (φ : TestFunction U ℝ ⊤) (v : E d) :
    IntegrableOn (fun x => L (F x) * fderiv ℝ φ x v) (U : Set (E d)) volume ∧
    IntegrableOn (fun x => L (fderiv ℝ F x v) * φ x) (U : Set (E d)) volume ∧
    (∫ x in (U : Set (E d)), L (F x) * fderiv ℝ φ x v) =
      -(∫ x in (U : Set (E d)), L (fderiv ℝ F x v) * φ x) := by
  let C := ‖L‖₊ * K
  have hp : LipschitzOnWith C (L ∘ F) (U : Set (E d)) :=
    L.lipschitz.comp_lipschitzOnWith hF
  obtain ⟨g,hg,he⟩ := hp.extend_real
  have he₁ : (fun x => g x * fderiv ℝ φ x v) =ᵐ[volume.restrict (U : Set (E d))]
      (fun x => L (F x) * fderiv ℝ φ x v) := by
    filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hx
    exact congrArg (fun t : ℝ => t * fderiv ℝ φ x v) (he hx).symm
  have he₂ : (fun x => fderiv ℝ g x v * φ x) =ᵐ[volume.restrict (U : Set (E d))]
      (fun x => L (fderiv ℝ F x v) * φ x) := by
    filter_upwards [hd,ae_restrict_mem U.isOpen.measurableSet] with x hx hu
    have hnear : g =ᶠ[𝓝 x] L ∘ F :=
      eventually_of_mem (U.isOpen.mem_nhds hu) (fun _ hy => (he hy).symm)
    have h := (L.hasFDerivAt.comp x hx).congr_of_eventuallyEq hnear
    rw [h.fderiv] <;> rfl
  have hc : Continuous (fun x => fderiv ℝ φ x v) :=
    (φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  have hs : HasCompactSupport (fun x => fderiv ℝ φ x v) :=
    (φ.hasCompactSupport.fderiv ℝ).comp_left (g := fun A : E d →L[ℝ] ℝ => A v)
      (show (fun A : E d →L[ℝ] ℝ => A v) 0 = 0 by simp)
  have hleft : Integrable (fun x => g x * fderiv ℝ φ x v) volume :=
    (hg.continuous.mul hc).integrable_of_hasCompactSupport hs.mul_left
  have hmeas : Measurable (fun x => fderiv ℝ g x v) :=
    (show Continuous (fun A : E d →L[ℝ] ℝ => A v) from
      continuous_id.clm_apply continuous_const).measurable.comp (measurable_fderiv ℝ g)
  have hloc : LocallyIntegrable (fun x => fderiv ℝ g x v) volume := by
    apply (locallyIntegrable_const (μ := (volume : Measure (E d))) ((C : ℝ)*‖v‖)).mono
      hmeas.aestronglyMeasurable
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs ((C : ℝ)*‖v‖),abs_of_nonneg (mul_nonneg C.coe_nonneg (norm_nonneg _))]
    exact ((fderiv ℝ g x).le_opNorm v).trans (mul_le_mul_of_nonneg_right
      (norm_fderiv_le_of_lipschitz ℝ hg) (norm_nonneg _))
  have hright : Integrable (fun x => fderiv ℝ g x v * φ x) volume := by
    simpa only [smul_eq_mul,mul_comm] using
      hloc.integrable_smul_left_of_hasCompactSupport φ.contDiff.continuous φ.hasCompactSupport
  refine ⟨hleft.integrableOn.congr he₁,hright.integrableOn.congr he₂,?_⟩
  rw [← integral_congr_ae he₁,← integral_congr_ae he₂]
  simpa only [inner_gradient_left] using
    RitzMain.Analysis.WeakGradient.setIntegral_gradient_test hg U φ v

def probe (w z : E d) : (E d →L[ℝ] E d) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A : E d →L[ℝ] E d => inner ℝ z (A w)
      map_add' := by intro A B; simp only [ContinuousLinearMap.add_apply,inner_add_right]
      map_smul' := by
        intro r A
        simp only [ContinuousLinearMap.smul_apply,inner_smul_right,RingHom.id_apply,smul_eq_mul] }

end WeakSecond

/-- An ordinary a.e. derivative, with a single operator bound and the
distributional identity for all directions and smooth tests. -/
theorem weakHessianOn_of_lipschitz {f : E d → E d}
    (hf : LipschitzOnWith K (fderiv ℝ f) (U : Set (E d))) :
    ∃ H : Public.WeakHessianOn f U,
      ∀ᵐ x ∂volume.restrict (U : Set (E d)), ‖H.field x‖ ≤ (K : ℝ) := by
  let F := fderiv ℝ f
  have hd : ∀ᵐ x ∂volume.restrict (U : Set (E d)), HasFDerivAt F (fderiv ℝ F x) x := by
    filter_upwards [hf.ae_differentiableWithinAt (μ := volume) U.isOpen.measurableSet,
      ae_restrict_mem U.isOpen.measurableSet] with x hx hu
    exact (hx.differentiableAt (U.isOpen.mem_nhds hu)).hasFDerivAt
  have hb : ∀ᵐ x ∂volume.restrict (U : Set (E d)), ‖fderiv ℝ F x‖ ≤ (K : ℝ) := by
    filter_upwards [hd,ae_restrict_mem U.isOpen.measurableSet] with x hx hu
    exact hx.le_of_lipschitzOn (U.isOpen.mem_nhds hu) hf
  exact ⟨⟨fderiv ℝ F,memLp_top_of_bound (measurable_fderiv ℝ F).aestronglyMeasurable
    (K : ℝ) hb,hd,
    fun φ v w z => (WeakSecond.test hf hd (WeakSecond.probe w z) φ v).1,
    fun φ v w z => (WeakSecond.test hf hd (WeakSecond.probe w z) φ v).2.1,
    fun φ v w z => (WeakSecond.test hf hd (WeakSecond.probe w z) φ v).2.2⟩,hb⟩

/-- The one-jet difference uses the same norm as the difference of
ordinary Fréchet derivatives, including when one of them vanishes. -/
theorem weakHessianOn_interior (f : E d → E d) (S : Set (E d))
    (A : ℝ) (hA : 0 ≤ A)
    (hf : ∀ x ∈ S, ∀ y ∈ S,
      ‖iteratedFDeriv ℝ 1 f x - iteratedFDeriv ℝ 1 f y‖ ≤ A * dist x y) :
    ∃ H : Public.WeakHessianOn f ⟨interior S,isOpen_interior⟩,
      ∀ᵐ x ∂volume.restrict (interior S), ‖H.field x‖ ≤ A := by
  apply weakHessianOn_of_lipschitz (K := ⟨A,hA⟩) (U := ⟨interior S,isOpen_interior⟩)
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [dist_eq_norm]
  have he := hf x (interior_subset hx) y (interior_subset hy)
  change ‖iteratedFDeriv ℝ (0+1) f x - iteratedFDeriv ℝ (0+1) f y‖ ≤ A * dist x y at he
  simpa only [iteratedFDeriv_succ_eq_comp_right,iteratedFDeriv_zero_eq_comp,
    Function.comp_apply,← map_sub,LinearIsometryEquiv.norm_map] using! he

end RitzPk.Completion.Geometry
