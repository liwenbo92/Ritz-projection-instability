import RitzPk.Polynomial.PhysicalGradient
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Radial integration by parts for compact scalar tests

The origin can be any physical point. We use Euclidean directional
derivatives of an actual test on the ambient space.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.LocalEnergy
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter Metric InnerProductSpace
open scoped ENNReal Distributions Topology
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

abbrev Whole (d : ℕ) := TestFunction (⊤ : TopologicalSpace.Opens (E d)) ℝ ⊤

def radial (ψ : Whole d) (a x : E d) := (d:ℝ) * ψ x + fderiv ℝ ψ x (x-a)

theorem radial_continuous (ψ : Whole d) (a : E d) : Continuous (radial ψ a) := by
  exact (continuous_const.mul ψ.contDiff.continuous).add
    ((ψ.contDiff.continuous_fderiv (by simp)).clm_apply (continuous_id.sub continuous_const))

theorem radial_integrable (ψ : Whole d) (a : E d) : Integrable (radial ψ a) volume := by
  apply (radial_continuous ψ a).integrable_of_hasCompactSupport
  apply HasCompactSupport.add ψ.hasCompactSupport.mul_left
  apply HasCompactSupport.of_support_subset_isCompact
    (show IsCompact (tsupport (fderiv ℝ ψ)) from ψ.hasCompactSupport.fderiv ℝ)
  intro x hx
  apply subset_tsupport
  intro he
  change fderiv ℝ ψ x = 0 at he
  exact hx (by dsimp only; rw [he]; rfl)

theorem radial_zero (ψ : Whole d) (a : E d) : (∫ x, radial ψ a x) = 0 := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let p (i : Fin d) (x : E d) := inner ℝ (b i) (x-a)
  have hp (i : Fin d) : ContDiff ℝ 1 (p i) :=
    contDiff_const.inner ℝ (contDiff_id.sub contDiff_const)
  have dp (i : Fin d) (x : E d) : fderiv ℝ (p i) x (b i) = 1 := by
    have h := ((innerSL ℝ (b i)).hasFDerivAt (x := x-a)).comp x
      ((hasFDerivAt_id x).sub_const a)
    rw [show p i = (innerSL ℝ (b i)) ∘ (fun x => id x - a) from rfl,h.fderiv]
    change inner ℝ (b i) (b i) = 1
    rw [real_inner_self_eq_norm_sq,b.orthonormal.1 i,one_pow]
  have htest (i : Fin d) :
      (∫ x, p i x * fderiv ℝ ψ x (b i)) = -(∫ x, ψ x) := by
    simpa only [inner_gradient_left,dp,one_mul] using smooth_integral_gradient_test (p i) (hp i) ψ (b i)
  have hi (i : Fin d) : Integrable (fun x => p i x * fderiv ℝ ψ x (b i)) volume := by
    have hcon := (ψ.contDiff.continuous_fderiv (by simp)).clm_apply (continuous_const (y := b i))
    have hc : HasCompactSupport (fun x => fderiv ℝ ψ x (b i)) :=
      (ψ.hasCompactSupport.fderiv ℝ).comp_left (g := fun L : E d →L[ℝ] ℝ => L (b i)) rfl
    exact ((hp i).continuous.mul hcon).integrable_of_hasCompactSupport hc.mul_left
  have he : (fun x => fderiv ℝ ψ x (x-a)) =
      fun x => ∑ i, p i x * fderiv ℝ ψ x (b i) := by
    ext x
    have h := congrArg (fderiv ℝ ψ x) (b.sum_repr' (x-a))
    simpa only [map_sum,map_smul,smul_eq_mul,p] using h.symm
  have ht : Integrable (fun x => (d:ℝ)*ψ x) volume :=
    (ψ.contDiff.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport).const_mul _
  unfold radial
  rw [integral_add ht (by rw [he]; exact integrable_finsetSum _ (fun i _ => hi i)),
    integral_const_mul,he,integral_finsetSum _ (fun i _ => hi i)]
  simp [htest]

end RitzPk.LocalEnergy
