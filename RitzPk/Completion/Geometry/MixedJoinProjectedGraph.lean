import RitzPk.Completion.Geometry.MixedJoinSecantPasting
import RitzMain.Realization.PerturbedGraphCoordinates
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.MixedJoin
open RitzMain.Geometry Set Filter
open scoped Topology

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Restrict the physical normal covector to the actual chart plane. -/
def projectedNormalForm (axis n : X) : tangentSubspace axis →L[ℝ] ℝ :=
  (innerSL ℝ n).comp (tangentSubspace axis).subtypeL

/-- The derivative forced by the normal and the fixed chart axis. -/
def projectedGraphSlope (axis n : X) : tangentSubspace axis →L[ℝ] ℝ :=
  (-((inner ℝ n axis)⁻¹)) • projectedNormalForm axis n

/-- A stationary normal scalar on the *whole open graph plane* is
transverse to the chart axis. Unit length rules out the zero normal. -/
theorem graph_transverse_of_stationary_normal
    (z axis n : X) (h : tangentSubspace axis → ℝ)
    (u : tangentSubspace axis) (hn : ‖n‖=1)
    (hstationary : HasFDerivAt
      (fun v => inner ℝ n (chartPoint z axis v (h v)))
      (0 : tangentSubspace axis →L[ℝ] ℝ) u) :
    inner ℝ n axis≠0 := by
  intro hzero
  have hlinear : HasFDerivAt
      (fun v => inner ℝ n (chartPoint z axis v (h v)))
      (projectedNormalForm axis n) u := by
    simpa [chartPoint,projectedNormalForm,inner_add_right,inner_smul_right,hzero]
      using ((projectedNormalForm axis n).hasFDerivAt (x := u)).const_add
        (inner ℝ n z)
  have he : projectedNormalForm axis n=0 := hlinear.unique hstationary
  let v : tangentSubspace axis := ⟨n, by
    change inner ℝ axis n=0
    rw [real_inner_comm]
    exact hzero⟩
  have hv := congrArg (fun A : tangentSubspace axis →L[ℝ] ℝ => A v) he
  change inner ℝ n n=0 at hv
  rw [real_inner_self_eq_norm_sq,hn] at hv
  norm_num at hv

/-- Solve the actual graph scalar identity for its height. This derives
the Fréchet derivative rather than asking for a differentiable graph as
an input. -/
theorem graph_height_hasFDerivAt_of_stationary_normal
    (z axis n : X) (h : tangentSubspace axis → ℝ)
    (u : tangentSubspace axis) (htransverse : inner ℝ n axis≠0)
    (hstationary : HasFDerivAt
      (fun v => inner ℝ n (chartPoint z axis v (h v)))
      (0 : tangentSubspace axis →L[ℝ] ℝ) u) :
    HasFDerivAt h (projectedGraphSlope axis n) u := by
  have hcalc := ((hstationary.sub_const (inner ℝ n z)).sub
    ((projectedNormalForm axis n).hasFDerivAt (x := u))).const_smul
      ((inner ℝ n axis)⁻¹)
  convert! hcalc using 1
  · ext v
    simp only [Pi.smul_apply,Pi.sub_apply,chartPoint,inner_add_right,inner_smul_right,
      projectedNormalForm,ContinuousLinearMap.comp_apply,innerSL_apply_apply,
      Submodule.subtypeL_apply,smul_eq_mul]
    field_simp [htransverse] <;> ring
  · ext v
    simp [projectedGraphSlope] <;> ring

/-- Continuity of the actual normal supplies continuity of the derived
height derivative. The nonzero denominators are proved pointwise by
transversality, not added as regularity assumptions. -/
theorem graph_height_contDiffOn_of_stationary_normal
    (z axis : X) (h : tangentSubspace axis → ℝ)
    (U : Set (tangentSubspace axis)) (hU : IsOpen U)
    (n : tangentSubspace axis → X) (hn : ContinuousOn n U)
    (hunit : ∀ u ∈ U, ‖n u‖=1)
    (hstationary : ∀ u ∈ U, HasFDerivAt
      (fun v => inner ℝ (n u) (chartPoint z axis v (h v)))
      (0 : tangentSubspace axis →L[ℝ] ℝ) u) :
    ContDiffOn ℝ 1 h U := by
  have htransverse : ∀ u ∈ U, inner ℝ (n u) axis≠0 := by
    intro u hu
    exact graph_transverse_of_stationary_normal z axis (n u) h u
      (hunit u hu) (hstationary u hu)
  have hform : Continuous (fun v : X => projectedNormalForm axis v) := by
    exact (innerSL ℝ).continuous.clm_comp continuous_const
  have hA : ContinuousOn (fun u => projectedGraphSlope axis (n u)) U := by
    exact ((hn.inner continuousOn_const).inv₀ htransverse).neg.smul
      (hform.comp_continuousOn hn)
  apply (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn
    (n := 0) hU.uniqueDiffOn).mpr
  refine ⟨?_,(fun u => projectedGraphSlope axis (n u)),
    contDiffOn_zero.mpr hA,?_⟩
  · intro hzero
    norm_num at hzero
  · intro u hu
    exact (graph_height_hasFDerivAt_of_stationary_normal z axis (n u) h u
      (htransverse u hu) (hstationary u hu)).hasFDerivWithinAt

end RitzPk.Completion.Geometry.MixedJoin
