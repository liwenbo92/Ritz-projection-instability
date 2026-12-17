import RitzPk.PolyV5Trace
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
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

open scoped Convolution
open ContinuousLinearMap MeasureTheory.Measure
variable {w : V → ℝ}

def cutoff : ContDiffBump (0 : ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
def bump (x : V) := cutoff (‖x‖^2)
def mass := ∫ x, bump x
def rho (h : ℝ) (x : V) := bump (h⁻¹ • x) / (h^2 * mass)

theorem bump_smooth : ContDiff ℝ ∞ bump :=
  cutoff.contDiff.comp (contDiff_id.norm_sq ℝ)

theorem bump_zero (hx : 1 ≤ ‖x‖) : bump x = 0 := by
  apply cutoff.zero_of_le_dist
  rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  change 1 ≤ ‖x‖^2
  nlinarith

theorem mass_pos : 0 < mass := by
  have hc : HasCompactSupport bump := by
    apply HasCompactSupport.intro (isCompact_closedBall (0:V) 1)
    intro x hx
    simp only [mem_closedBall,dist_zero_right,not_le] at hx
    exact bump_zero hx.le
  have he : bump 0 = 1 := by
    simp only [bump,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
    exact cutoff.one_of_mem_closedBall (mem_closedBall_self cutoff.rIn_pos.le)
  exact bump_smooth.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hc
    (x:=0) (fun _ => cutoff.nonneg) (by rw [he]; norm_num)

variable {h : ℝ}
theorem rho_smooth (h : ℝ) : ContDiff ℝ ∞ (rho h) :=
  by
  have hs : ContDiff ℝ ∞ (fun x : V => h⁻¹ • x) :=
    (contDiff_const (c:=h⁻¹)).smul contDiff_id
  exact (bump_smooth.comp hs).div_const (h^2 * mass)

theorem rho_zero (hh : 0 < h) (hx : h ≤ ‖x‖) : rho h x = 0 := by
  have he : 1 ≤ ‖h⁻¹ • x‖ := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ h⁻¹),← div_eq_inv_mul,
      le_div_iff₀ hh,one_mul]
    exact hx
  simp [rho,bump_zero he]

theorem rho_compact (hh : 0 < h) : HasCompactSupport (rho h) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0:V) h)
  intro y hy
  simp only [mem_closedBall,dist_zero_right,not_le] at hy
  exact rho_zero hh hy.le

theorem rho_radial {y : V} (h : ℝ) (he : ‖x‖ = ‖y‖) : rho h x = rho h y := by
  simp [rho,bump,norm_smul,he]

theorem rho_int (hh : 0 < h) : ∫ x, rho h x = 1 := by
  unfold rho
  rw [integral_div,integral_comp_inv_smul_of_nonneg volume bump hh.le]
  have hf : Module.finrank ℝ V = 2 := by simp [E]
  rw [hf,smul_eq_mul]
  exact div_self (mul_pos (pow_pos hh 2) mass_pos).ne'

theorem rho_nn (h : ℝ) (x : V) : 0 ≤ rho h x :=
  div_nonneg cutoff.nonneg (mul_nonneg (sq_nonneg _) mass_pos.le)

theorem rho_le (h : ℝ) (x : V) : rho h x ≤ 1 / (h^2 * mass) :=
  div_le_div_of_nonneg_right cutoff.le_one (mul_nonneg (sq_nonneg _) mass_pos.le)

end RitzPk.PlanarV5.Regular
