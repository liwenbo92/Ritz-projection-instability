import RitzPk.LocalClosure
import RitzPk.Completion.Core.PhysicalFamilies

/-!
# The planar energy cost uses the prescribed logarithm

The choice of the weight is uniform in the cell and in the mesh. Only
the center and the regularization radius depend on the cell.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.LocalEnergy
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter Metric InnerProductSpace
open scoped ENNReal Distributions Topology
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

open RitzPk.Completion

def logCost (B ell : ℝ) := 2 + Real.log (1+2*B^2) + 2 * |Real.log ell|

theorem logCost_ge (B ell : ℝ) : 2 ≤ logCost B ell := by
  unfold logCost
  linarith [Real.log_nonneg (show 1 ≤ 1+2*B^2 by nlinarith [sq_nonneg B]),
    abs_nonneg (Real.log ell)]

theorem log_bound {B ell μ R r : ℝ} (hl : 0 < ell) (hm : 0 < μ)
    (hR : μ ≤ R) (hRB : R ≤ B) (hr : 0 ≤ r) (hrB : r ≤ B) :
    Real.log (R^2+r^2) - Real.log (R^2) ≤ logCost B ell * logScale ell μ := by
  have ht := hm.trans_le hR
  have h₁ : R^2 + r^2 ≤ 1 + 2*B^2 := by
    linarith [pow_le_pow_left₀ ht.le hRB 2,pow_le_pow_left₀ hr hrB 2]
  have h₂ := Real.log_le_log (by positivity : 0 < R^2 + r^2) h₁
  have h₃ := Real.log_le_log hm hR
  have h₄ := mul_le_mul_of_nonneg_right (logCost_ge B ell) (abs_nonneg (Real.log (μ/ell)))
  have h₅ := neg_le_abs (Real.log (μ/ell))
  have h₆ := neg_le_abs (Real.log ell)
  rw [Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  unfold logCost logScale at *
  rw [Real.log_div hm.ne' hl.ne'] at h₄ h₅ ⊢
  linarith

theorem log_weight (hd : 2 ≤ d) {B ell μ R : ℝ} {a : E d} (hl : 0 < ell)
    (hm : 0 < μ) (hR : μ ≤ R) (hRB : R ≤ B)
    (hΩ : ∀ x ∈ Ω, ‖x-a‖ ≤ B) :
    Weight Ω a R (logCost B ell * logScale ell μ)⁻¹ (logCost B ell * logScale ell μ) := by
  have hr := hm.trans_le hR
  let A := logCost B ell * logScale ell μ
  have ha : 1 ≤ A := one_le_mul_of_one_le_of_one_le
    ((by norm_num : (1:ℝ) ≤ 2).trans (logCost_ge B ell)) (logScale_ge_one _ _)
  have hap : 0 < A := zero_lt_one.trans_le ha
  have hd' : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  refine ⟨hr,ha,?_,?_⟩
  · change A⁻¹ ≤ (d:ℝ)-2+2*A⁻¹
    linarith [inv_pos.mpr hap]
  intro x hx
  let z := Real.log (R^2+‖x-a‖^2) - Real.log (R^2)
  have hz : 0 ≤ z := sub_nonneg.mpr (Real.log_le_log (by positivity)
    (le_add_of_nonneg_right (sq_nonneg _)))
  have hz' : z ≤ A := log_bound hl hm hR hRB (norm_nonneg _) (hΩ _ hx)
  change 1 ≤ 1 + A⁻¹*z ∧ 1 + A⁻¹*z ≤ 2
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  · have hu := mul_le_mul_of_nonneg_left hz' (inv_nonneg.mpr hap.le)
    rw [inv_mul_cancel₀ hap.ne'] at hu
    linarith

end RitzPk.LocalEnergy
