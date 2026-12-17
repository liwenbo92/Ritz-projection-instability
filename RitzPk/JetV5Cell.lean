import RitzPk.GreenV5Rate
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import RitzMain.Realization.PhysicalMeshInterpolationError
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
variable (M : BoundaryFittedMesh Ω) (hΩ : Bornology.IsBounded (Ω : Set V))
local notation "T" => simplicialTopCells M.complex
local notation "cell" => simplicialTopCellHull M.complex
local notation "F" => simplicialFullPk Ω 1 M.complex
local notation "R" => meshRitz (by decide) Ω hΩ 1 M
local notation "H" => M.maxDiameter
local notation "L" => (1+|Real.log M.minDiameter|)

open AffineInterpolation CornerV5
open scoped NNReal
variable {D : ℝ≥0} {f : V → ℝ} {κ : ℝ}

theorem remainder (hc : Convex ℝ (Ω : Set V)) (hf : Continuous f)
    (hd : ∀ x ∈ Ω, DifferentiableAt ℝ f x)
    (hl : LipschitzOnWith D (fderiv ℝ f) Ω) {x : V} (hx : x ∈ Ω)
    {y : V} (hy : y ∈ closure (Ω : Set V)) :
    ‖f y - f x - fderiv ℝ f x (y-x)‖ ≤ (D:ℝ)*‖y-x‖^2 := by
  have h : IsClosed {t : V | ‖f t - f x - fderiv ℝ f x (t-x)‖ ≤ (D:ℝ)*‖t-x‖^2} :=
    isClosed_le (by fun_prop) (by fun_prop)
  exact (closure_minimal (fun _ ht => first_order_remainder_le_of_lipschitz_fderiv hc hd hl hx ht) h) hy

theorem local_jet (hc : Convex ℝ (Ω : Set V)) (hf : Continuous f)
    (hd : ∀ x ∈ Ω, DifferentiableAt ℝ f x)
    (hl : LipschitzOnWith D (fderiv ℝ f) Ω) (hk : M.ShapeBound κ)
    (s : T) {x : V} (hx : x ∈ cell s) (hx' : x ∈ Ω) :
    let p := physicalCellNodalAffine M.complex f s
    |p x-f x| ≤ (D:ℝ)*diam (cell s)^2 ∧
      ‖fderiv ℝ p x - fderiv ℝ f x‖ ≤ 3*κ*(D:ℝ)*diam (cell s) := by
  let b := physicalTopCellBasis M.complex s
  have ht : convexHull ℝ (Set.range b) = cell s := by
    rw [range_physicalTopCellBasis]; rfl
  have hv (i) : ‖f (b i) - f x - fderiv ℝ f x (b i - x)‖ ≤ (D:ℝ)*diam (cell s)^2 := by
    have hi : b i ∈ cell s := ht ▸ subset_convexHull ℝ (Set.range b) (mem_range_self i)
    have hi' : b i ∈ closure (Ω : Set V) := by
      rw [← M.carrier_eq]
      exact M.complex.convexHull_subset_space s.property.1 hi
    apply (remainder hc hf hd hl hx' hi').trans
    rw [← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg
      (dist_le_diam_of_mem (simplicialTopCellHull_isBounded _ s) hi hx) 2) D.coe_nonneg
  constructor
  · rw [← Real.norm_eq_abs]
    change ‖nodal b (f ∘ b) x - f x‖ ≤ _
    rw [nodal_error_eq_remainder b f x (fderiv ℝ f x)]
    exact nodal_norm_le b _ (ht.symm ▸ hx) hv
  change ‖fderiv ℝ (nodal b (f ∘ b)) x - fderiv ℝ f x‖ ≤ _
  rw [nodal_fderiv,nodalDerivative_sub_firstOrder b f x (fderiv ℝ f x)]
  apply (nodalDerivative_norm_le b _).trans
  apply le_trans (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hv i) (norm_nonneg _))
  rw [← Finset.sum_mul]
  have hg := sum_coordDerivative_mul_diam_le_of_shape b (Γ:=κ)
    (by rw [ht]; exact (hk s).1) (by rw [ht]; exact (hk s).2)
  rw [ht] at hg
  norm_num at hg
  linarith only [mul_le_mul_of_nonneg_right hg
    (mul_nonneg D.coe_nonneg (diam_nonneg (s:=cell s)))]

end RitzPk.PlanarV5
