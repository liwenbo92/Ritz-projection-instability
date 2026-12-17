import RitzPk.TaylorV5Point
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace RitzPk.PlanarV5.Regular
open RitzMain.Analysis.Sobolev Set Filter MeasureTheory Metric InnerProductSpace
open scoped Classical Topology Distributions ContDiff ENNReal
local notation "V" => E 2
local notation "B" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => RitzPk.directional
local notation "lap" => RitzPk.polynomialLaplacian
variable {Ω : TopologicalSpace.Opens V} {f g : V → ℝ} {x : V}

open Polygon
variable {S : Set V} {y : V}
local notation "I" => Icc (0:ℝ) 1

theorem ray_mass (hc : IsCompact S) (hs : Convex ℝ S) (hy : y ∈ S)
    {t : ℝ} (ht : t ∈ I) (hg : Continuous g) (hn : ∀ x, 0 ≤ g x) :
    (∫ x in S, t^2 * g (ray y x t)) ≤ ∫ x in S, g x := by
  rcases ht.1.eq_or_lt with he|hp
  · rw [← he]
    simpa using (integral_nonneg (μ:=volume.restrict S) (f:=g) hn)
  let T := fun x => ray y x t
  have him : T '' S ⊆ S := by
    rintro _ ⟨x,hx,rfl⟩
    rw [show T x = (1-t) • y + t • x by unfold T ray; module]
    exact hs hy hx (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hi : Function.Injective T := by
    intro x z h
    simp only [T,ray,add_right_inj] at h
    exact sub_left_inj.mp ((smul_right_injective V hp.ne') h)
  have hd (x : V) : HasFDerivAt T (t • ContinuousLinearMap.id ℝ V) x :=
    (((hasFDerivAt_id x).sub_const y).const_smul t).const_add y
  have hdet : |(t • ContinuousLinearMap.id ℝ V).det| = t^2 := by
    change |(t • (LinearMap.id : V →ₗ[ℝ] V)).det| = t^2
    rw [LinearMap.det_smul,LinearMap.det_id,show Module.finrank ℝ V = 2 by simp [E],mul_one,
      abs_of_pos (pow_pos hp 2)]
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume hc.measurableSet
    (fun x _ => (hd x).hasFDerivWithinAt) hi.injOn g
  simp only [hdet,smul_eq_mul] at h
  exact h.symm.trans_le (setIntegral_mono_set (hg.continuousOn.integrableOn_compact hc)
    (Eventually.of_forall hn) (Eventually.of_forall fun _ => @him _))

def along (g : V → ℝ) (y x : V) (t : ℝ) := t^2 * g (ray y x t)

theorem along_cont (hg : Continuous g) (y : V) :
    Continuous (Function.uncurry (along g y)) := by
  unfold Function.uncurry along ray
  fun_prop

theorem along_int (hc : IsCompact S) (hg : Continuous g) (y : V) :
    Integrable (Function.uncurry (along g y)) ((volume.restrict S).prod (volume.restrict I)) := by
  rw [Measure.prod_restrict]
  exact (along_cont hg y).continuousOn.integrableOn_compact (hc.prod isCompact_Icc)

theorem along_mass (hc : IsCompact S) (hs : Convex ℝ S) (hy : y ∈ S)
    (hg : Continuous g) (hn : ∀ x, 0 ≤ g x) :
    (∫ x in S, ∫ t in I, along g y x t) ≤ ∫ x in S, g x := by
  have hi := along_int hc hg y
  rw [integral_integral_swap hi]
  have h : (∫ t in I, ∫ x in S, along g y x t) ≤ ∫ _t in I, (∫ x in S, g x) := by
    apply integral_mono_ae hi.integral_prod_right (integrable_const _)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact ray_mass hc hs hy ht hg hn
  simpa [setIntegral_const,Real.volume_real_Icc] using h

end RitzPk.PlanarV5.Regular
