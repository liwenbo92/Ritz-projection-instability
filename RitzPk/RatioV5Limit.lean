import RitzPk.RatioV5Supply
import RitzPk.FixedError
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace RitzPk.PlanarV5
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Filter Metric InnerProductSpace
open scoped Classical ENNReal Topology Distributions ContDiff
local notation "V" => E 2
local notation "B" => EuclideanSpace.basisFun (Fin 2) ℝ
variable {Ω : TopologicalSpace.Opens V} (M : BoundaryFittedMesh Ω)
local notation "T" => simplicialTopCells M.complex
local notation "cell" => simplicialTopCellHull M.complex
open LocalEnergy Completion
variable (hΩ : Bornology.IsBounded (Ω : Set V))
local notation "F" => simplicialFullPk Ω 1 M.complex
local notation "R" => meshRitz (by decide) Ω hΩ 1 M
local notation "H" => M.maxDiameter
local notation "L" => (1+|Real.log M.minDiameter|)

def outputSize (w : TestFunction Ω ℝ ⊤) :=
  (physicalEssentialSup Ω (R (H01_test Ω w))).toReal

def errorSize (w : TestFunction Ω ℝ ⊤) :=
  (physicalEssentialSup Ω (H01_test Ω w - R (H01_test Ω w))).toReal

theorem size_bounds (hne : (Ω : Set V).Nonempty) {κ D : ℝ} (hk : M.ShapeBound κ)
    (w : TestFunction Ω ℝ ⊤)
    (hw : eLpNorm (w : V → ℝ) ∞ (volume.restrict (Ω : Set V)) = 1)
    (hs : volume.real (tsupport w) ≤ D*H^2) :
    physicalEssentialSup Ω (H01_test Ω w - R (H01_test Ω w)) ≠ ⊤ ∧
    |errorSize M hΩ w - outputSize M hΩ w| ≤ 1 ∧
    (outputSize M hΩ w)^2 ≤ (2*D*energyCost Ω κ)*L*(H^2*maxHessian w) := by
  have hu : physicalEssentialSup Ω (H01_test Ω w) = 1 :=
    (eLpNorm_congr_ae (ae_restrict_of_ae (testPairLinear_value_ae Ω w))).trans hw
  have hv : physicalEssentialSup Ω (R (H01_test Ω w)) ≠ ⊤ :=
    (affineTrialStage Ω hΩ 1 M).supFinite (projected M hΩ _)
  have ht := sub_sup_real (test_finite w) hv
  refine ⟨ht.1,?_,?_⟩
  · have hl := (sub_sup_real (test_finite w) ht.1).2
    have hh := ht.2
    rw [sub_sub_cancel,hu,ENNReal.toReal_one] at hl
    rw [hu,ENNReal.toReal_one] at hh
    unfold errorSize outputSize
    rw [abs_le]
    constructor <;> linarith
  have h := support_energy w ((affineTest_essential_bound_iff w 1 zero_le_one).mp
    (by rw [hw,ENNReal.ofReal_one]))
  have hb : 0 < domainLog Ω := zero_lt_two.trans_le (logCost_ge _ _)
  have ha := area_unit_pos
  refine (projection_squared M hΩ hne hk (H01_test Ω w)).trans ?_
  have hn : 0 ≤ energyCost Ω κ * L := by unfold energyCost; positivity
  apply (mul_le_mul_of_nonneg_left (h.trans
    (mul_le_mul_of_nonneg_left hs (mul_nonneg zero_le_two (hessian_nonneg w)))) hn).trans
  exact le_of_eq (by ring)

theorem positive_scale {y z l : ℕ → ℝ} {A : ℝ} (ha : 0 ≤ A)
    (hl : ∀ j, 1 ≤ l j)
    (h : ∀ j, y j ^ 2 ≤ A*l j*z j)
    (hy : Tendsto (fun j => y j / l j) atTop atTop) :
    ∀ᶠ j in atTop, 0 < z j := by
  filter_upwards [hy.eventually (eventually_gt_atTop 1)] with j hj
  have hp := zero_lt_one.trans_le (hl j)
  have hj' := (lt_div_iff₀ hp).mp hj
  have hb := (sq_pos_of_pos (show 0 < y j by linarith)).trans_le (h j)
  exact pos_of_mul_pos_right hb (mul_nonneg ha hp.le)

theorem ratio_convergence {e y z l : ℕ → ℝ} {A : ℝ} (ha : 0 ≤ A)
    (hl : ∀ j, 1 ≤ l j) (he : ∀ j, 0 ≤ e j)
    (h : ∀ j, |e j - y j| ≤ 1 ∧ y j ^ 2 ≤ A*l j*z j)
    (hy : Tendsto (fun j => y j / l j) atTop atTop) :
    (∀ᶠ j in atTop, 0 < z j) ∧ Tendsto (fun j => e j / z j) atTop (𝓝 0) := by
  have hz := positive_scale ha hl (fun j => (h j).2) hy
  have ht : Tendsto (fun j => (2*A) * (y j / l j)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero,Pi.inv_apply] using hy.inv_tendsto_atTop.const_mul (2*A)
  refine ⟨hz,tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_⟩
  · filter_upwards [hz] with j hj
    exact div_nonneg (he j) hj.le
  filter_upwards [hz,hy.eventually (eventually_gt_atTop 1)] with j hj hu
  have hp := zero_lt_one.trans_le (hl j)
  have hyj : 1 < y j := (hl j).trans_lt (by simpa using (lt_div_iff₀ hp).mp hu)
  rw [inv_div,← mul_div_assoc,div_le_div_iff₀ hj (zero_lt_one.trans hyj)]
  have hs := (abs_le.mp (h j).1).2
  nlinarith only [mul_le_mul_of_nonneg_right (show e j ≤ 2*y j by linarith)
    (zero_lt_one.trans hyj).le,(h j).2]

end RitzPk.PlanarV5
