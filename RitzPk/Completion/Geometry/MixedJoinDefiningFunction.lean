import RitzPk.Completion.Geometry.MixedJoinProjectedGraph
import RitzMain.Geometry.Coorientation
import Mathlib.Analysis.Calculus.Gradient.Basic

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.MixedJoin
open RitzMain.Geometry Set Filter
open scoped Topology

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

def projectedDefiningFunction (z axis : X) (haxis : ‖axis‖=1)
    (h : tangentSubspace axis → ℝ) (y : X) : ℝ :=
  inner ℝ axis (y-z)-h (tangentProjection axis haxis (y-z))

/-- The graph derivative gives the full ambient normal covector. The
scalar is nonzero here; its positivity is a separate actual-side fact. -/
theorem projectedDefiningFunction_hasFDerivAt
    (z axis n : X) (haxis : ‖axis‖=1) (h : tangentSubspace axis → ℝ)
    (htransverse : inner ℝ n axis≠0)
    (hh : HasFDerivAt h (projectedGraphSlope axis n) 0) :
    HasFDerivAt (projectedDefiningFunction z axis haxis h)
      ((inner ℝ n axis)⁻¹ • innerSL ℝ n) z := by
  have hp : HasFDerivAt (fun y : X => tangentProjection axis haxis (y-z))
      (tangentProjection axis haxis) z := by
    simpa only [ContinuousLinearMap.comp_id,Function.comp_def] using!
      (tangentProjection axis haxis).hasFDerivAt.comp z (hasFDerivAt_sub_const z)
  have hlin : HasFDerivAt (fun y : X => inner ℝ axis (y-z))
      (innerSL ℝ axis) z := by
    simpa only [ContinuousLinearMap.comp_id,Function.comp_def,innerSL_apply_apply] using!
      (innerSL ℝ axis).hasFDerivAt.comp z (hasFDerivAt_sub_const z)
  have hh' : HasFDerivAt h (projectedGraphSlope axis n)
      (tangentProjection axis haxis (z-z)) := by simpa only [sub_self,map_zero] using hh
  have he : innerSL ℝ axis-(projectedGraphSlope axis n).comp
      (tangentProjection axis haxis)=(inner ℝ n axis)⁻¹ • innerSL ℝ n := by
    ext v
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smul_apply,innerSL_apply_apply,projectedGraphSlope,
      projectedNormalForm,smul_eq_mul]
    change inner ℝ axis v-(-((inner ℝ n axis)⁻¹)*
      inner ℝ n (tangentProjection axis haxis v : X))=
        (inner ℝ n axis)⁻¹*inner ℝ n v
    rw [tangentProjection_coe,tangentPart,inner_sub_right,inner_smul_right]
    field_simp [htransverse] <;> ring
  rw [← he]
  exact hlin.sub (hh'.comp z hp)

theorem projectedDefiningFunction_gradient [FiniteDimensional ℝ X]
    (z axis n : X) (haxis : ‖axis‖=1) (h : tangentSubspace axis → ℝ)
    (htransverse : inner ℝ n axis≠0)
    (hh : HasFDerivAt h (projectedGraphSlope axis n) 0) :
    gradient (projectedDefiningFunction z axis haxis h) z=
      (inner ℝ n axis)⁻¹ • n := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left,
    (projectedDefiningFunction_hasFDerivAt z axis n haxis h htransverse hh).fderiv]
  simp only [ContinuousLinearMap.smul_apply,innerSL_apply_apply,
    real_inner_smul_left,smul_eq_mul]

/-- A continuous local defining function is nonpositive on the actual
closure. This allows a closed-cell inward chord at a facet corner: the
chord need not lie in the simplex interior. -/
theorem local_sublevel_nonpos_on_closure
    {S U : Set X} (hU : IsOpen U) {f : X → ℝ}
    (hf : ContinuousOn f U)
    (hside : ∀ y ∈ U, y ∈ S ↔ f y<0)
    {x : X} (hx : x ∈ closure S) (hxU : x ∈ U) : f x≤0 := by
  by_contra hnot
  have hpos : 0<f x := lt_of_not_ge hnot
  have hc : ContinuousAt f x := hf.continuousAt (hU.mem_nhds hxU)
  have he : ∀ᶠ y in 𝓝 x, 0<f y := hc.eventually (Ioi_mem_nhds hpos)
  have hfreq : ∃ᶠ y in 𝓝 x, y ∈ S := mem_closure_iff_frequently.mp hx
  obtain ⟨y,hyS,hypos,hyU⟩ := (hfreq.and_eventually
    (he.and (hU.mem_nhds hxU))).exists
  exact (not_lt_of_gt hypos) ((hside y hyU).mp hyS)

end RitzPk.Completion.Geometry.MixedJoin
