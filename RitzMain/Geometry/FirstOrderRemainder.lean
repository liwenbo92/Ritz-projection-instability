import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
First-order Taylor control for the actual vector-valued function and derivative.

The estimate follows from the convex mean-value theorem applied after subtracting
the linear derivative at the base point. Its compact C2 wrapper derives the
Lipschitz derivative bound from actual differentiability on an open neighborhood.
No Taylor-remainder estimate or geometric interpolation result is a premise.
-/

set_option autoImplicit false
open scoped NNReal
open Set Filter Topology

namespace RitzMain.Geometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A Lipschitz actual derivative gives a quadratic first-order remainder on a
convex set. The fixed factor one is sufficient for the physical interpolation
estimates; the sharper factor one half is not needed here. -/
theorem first_order_remainder_le_of_lipschitz_fderiv
    {f : E → F} {S : Set E} {K : ℝ≥0}
    (hS : Convex ℝ S) (hf : ∀ z ∈ S, DifferentiableAt ℝ f z)
    (hLip : LipschitzOnWith K (fderiv ℝ f) S)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    ‖f y - f x - (fderiv ℝ f x) (y - x)‖ ≤ (K : ℝ) * ‖y - x‖^2 := by
  let r : E → F := fun z => f z - (fderiv ℝ f x) z
  have hseg : segment ℝ x y ⊆ S := hS.segment_subset hx hy
  have hr : ∀ z ∈ segment ℝ x y,
      HasFDerivWithinAt r (fderiv ℝ f z - fderiv ℝ f x) (segment ℝ x y) z := by
    intro z hz
    exact ((hf z (hseg hz)).hasFDerivAt.sub
      (fderiv ℝ f x).hasFDerivAt).hasFDerivWithinAt
  have hbound : ∀ z ∈ segment ℝ x y,
      ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ (K : ℝ) * ‖y - x‖ := by
    intro z hz
    have hdiff : ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ (K : ℝ) * ‖z - x‖ := by
      simpa only [dist_eq_norm] using hLip.dist_le_mul z (hseg hz) x hx
    exact hdiff.trans (mul_le_mul_of_nonneg_left
      (norm_sub_le_of_mem_segment hz) K.coe_nonneg)
  have hmean : ‖r y - r x‖ ≤ ((K : ℝ) * ‖y - x‖) * ‖y - x‖ :=
    (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le hr hbound
      (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  have halg : r y - r x = f y - f x - (fderiv ℝ f x) (y - x) := by
    simp only [r, map_sub]
    abel
  calc
    ‖f y - f x - (fderiv ℝ f x) (y - x)‖ = ‖r y - r x‖ := congrArg norm halg.symm
    _ ≤ ((K : ℝ) * ‖y - x‖) * ‖y - x‖ := hmean
    _ = (K : ℝ) * ‖y - x‖^2 := by ring

/-- On a fixed compact convex subset of an open C2 region, one constant controls
both the actual derivative's Lipschitz variation and every quadratic remainder.
The constant is chosen before the two points. -/
theorem exists_lipschitz_fderiv_and_quadratic_remainder
    {f : E → F} {U S : Set E}
    (hU : IsOpen U) (hS : IsCompact S) (hconv : Convex ℝ S) (hSU : S ⊆ U)
    (hf : ContDiffOn ℝ 2 f U) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fderiv ℝ f) S ∧
      ∀ x ∈ S, ∀ y ∈ S,
        ‖f y - f x - (fderiv ℝ f x) (y - x)‖ ≤ (K : ℝ) * ‖y - x‖^2 := by
  have hDF : ContDiffOn ℝ 1 (fderiv ℝ f) U :=
    hf.fderiv_of_isOpen hU (by norm_num)
  obtain ⟨K, hK⟩ := (hDF.mono hSU).exists_lipschitzOnWith one_ne_zero hconv hS
  refine ⟨K, hK, ?_⟩
  intro x hx y hy
  apply first_order_remainder_le_of_lipschitz_fderiv hconv _ hK hx hy
  intro z hz
  exact (hf.contDiffAt (hU.mem_nhds (hSU hz))).differentiableAt (by norm_num)

end RitzMain.Geometry
