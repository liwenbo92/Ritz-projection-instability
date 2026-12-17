import RitzPk.MomentV5Pair
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace RitzPk.PlanarV5
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Filter Metric
open scoped Classical ENNReal Topology
local notation "V" => E 2
local notation "P" => V →ᵃ[ℝ] ℝ
variable {Ω : TopologicalSpace.Opens V}
open LocalEnergy Completion

open scoped Distributions ContDiff
open InnerProductSpace
variable (hΩ : Bornology.IsBounded (Ω : Set V))

def vectorWeight (z : V) : FunctionL2 2 →L[ℝ] GradientL2 2 :=
  timesVector hΩ (continuous_id.sub (continuous_const (y:=z)))

theorem weighted_ae (z : V) (q : GraphL2 2) (hq : q ∈ H01 Ω) :
    vectorWeight hΩ z q.1 =ᵐ[volume] (fun x => q.1 x • (x-z)) :=
  mult_ae hΩ (continuous_id.sub (continuous_const (y:=z)))
    (ContinuousLinearMap.lsmul ℝ ℝ (E:=V)).flip _ (H01_zero_outside Ω hq).1

theorem mixed (z : V) (u : H01 Ω) :
    inner ℝ (H01_gradient Ω u) (vectorWeight hΩ z (H01_value Ω u)) = -‖H01_value Ω u‖^2 := by
  let S := {q : GraphL2 2 | inner ℝ q.2 (vectorWeight hΩ z q.1) = -‖q.1‖^2}
  have hc : IsClosed S := isClosed_eq (continuous_snd.inner
    ((vectorWeight hΩ z).continuous.comp continuous_fst)) (continuous_fst.norm.pow 2).neg
  have hi : Set.range (testPairLinear Ω) ⊆ S := by
    rintro _ ⟨φ,rfl⟩
    let q := testPairLinear Ω φ
    let w := vectorWeight hΩ z q.1
    let ψ : Whole 2 := ⟨fun x => φ x * φ x,φ.contDiff.mul φ.contDiff,
      φ.hasCompactSupport.mul_right,subset_univ _⟩
    have he : radial ψ z =ᵐ[volume] fun x =>
        2*‖q.1 x‖^2 + 2*inner ℝ (q.2 x) (w x) := by
      filter_upwards [weighted_ae hΩ z q (testPairLinear_mem_H01 Ω φ),
        testPairLinear_value_ae Ω φ,testPairLinear_gradient_ae Ω φ] with x hx hv hg
      have hd := (φ.contDiff.differentiable (by simp) x).hasFDerivAt
      have h := hd.mul hd
      change HasFDerivAt (ψ : V → ℝ) _ x at h
      change q.1 x = _ at hv
      change q.2 x = _ at hg
      change w x = _ at hx
      rw [hx,hv,hg,radial,h.fderiv,real_inner_smul_right,inner_gradient_left]
      change (↑(2:ℕ) : ℝ) * (φ x * φ x) + _ = _
      simp [Real.norm_eq_abs,sq_abs]
      ring
    have h := (integral_congr_ae he).symm.trans (radial_zero ψ z)
    rw [integral_add ((Lp.memLp q.1).norm.integrable_sq.const_mul _)
      ((L2.integrable_inner (𝕜:=ℝ) q.2 w).const_mul _),integral_const_mul,integral_const_mul,
      ← lp_sq,← L2.inner_def] at h
    change inner ℝ q.2 w = -‖q.1‖^2
    linarith
  exact (hc.closure_subset_iff.mpr hi) u.property

end RitzPk.PlanarV5
