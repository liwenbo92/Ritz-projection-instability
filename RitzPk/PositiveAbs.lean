import RitzPk.Certificates.Calibration
import RitzPk.Certificates.PhysicalProfiles
import RitzPk.Certificates.SmoothObservation
import RitzPk.Completion.Geometry.HostCutoff

/-!
# A smooth substitute for the absolute value of a compact test

The scalar regularization vanishes at zero and has derivative of
absolute value at most one. Its defect can therefore be filled by an
arbitrarily small compact bump on the prescribed open neighborhood.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.PositiveTests
open RitzMain.Analysis.Sobolev Set Filter MeasureTheory Completion
open scoped Classical ENNReal Topology Distributions

variable {d k : ℕ} {D Ω : TopologicalSpace.Opens (E d)} {ε : ℝ}

def scalar (ε t : ℝ) : ℝ := Real.sqrt (t^2+ε^2) - ε

theorem scalar_zero (h : 0 < ε) : scalar ε 0 = 0 := by
  rw [scalar,zero_pow (by decide : 2 ≠ 0),zero_add,Real.sqrt_sq h.le,sub_self]

theorem scalar_bounds (h : 0 < ε) (t : ℝ) :
    0 ≤ scalar ε t ∧ scalar ε t ≤ |t| ∧ |t| ≤ scalar ε t + ε := by
  have he := Real.sq_sqrt (show 0 ≤ t^2+ε^2 by positivity)
  have ha := Real.sqrt_nonneg (t^2+ε^2)
  have ht := sq_abs t
  unfold scalar
  refine ⟨?_,?_,?_⟩
  · nlinarith [sq_nonneg t]
  · nlinarith [abs_nonneg t,mul_nonneg h.le (abs_nonneg t)]
  · nlinarith [abs_nonneg t]

theorem scalar_smooth (h : 0 < ε) : ContDiff ℝ (↑(⊤ : ℕ∞)) (scalar ε) := by
  exact (((contDiff_id.pow 2).add contDiff_const).sqrt
    (fun x => (by change x^2+ε^2 ≠ 0; positivity))).sub contDiff_const

theorem scalar_derivative (h : 0 < ε) (t : ℝ) :
    ∃ b : ℝ, |b| ≤ 1 ∧ HasDerivAt (scalar ε) b t := by
  have hf : HasDerivAt (fun y : ℝ => y^2+ε^2) (2*t) t := by
    simpa using ((hasDerivAt_id' t).pow 2).add_const (ε^2)
  have hp : 0 < t^2+ε^2 := by positivity
  refine ⟨_,?_,(hf.sqrt hp.ne').sub_const ε⟩
  have hu := (scalar_bounds h t).2.2
  rw [scalar,sub_add_cancel] at hu
  rw [abs_div,abs_mul,abs_mul,abs_of_pos (Real.sqrt_pos.mpr hp),abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (div_le_one (by positivity)).mpr (mul_le_mul_of_nonneg_left hu (by norm_num))

def soft (h : 0 < ε) (w : TestFunction D ℝ ⊤) : TestFunction D ℝ ⊤ :=
  ⟨scalar ε ∘ w,(scalar_smooth h).comp w.contDiff,
    w.hasCompactSupport.comp_left (scalar_zero h),
    (tsupport_comp_subset (scalar_zero h) _).trans w.tsupport_subset⟩

def energy (w : TestFunction D ℝ ⊤) := ‖H01_gradient D (H01_test D w)‖

theorem soft_energy (h : 0 < ε) (w : TestFunction D ℝ ⊤) :
    energy (soft h w) ≤ energy w := by
  apply test_gradient_energy_le
  intro x
  obtain ⟨b,hb,hf⟩ := scalar_derivative h (w x)
  have hw := (w.contDiff.differentiable (by simp) x).hasFDerivAt
  have hd := (hf.comp_hasFDerivAt x hw).fderiv
  change ‖(InnerProductSpace.toDual ℝ (E d)).symm
    (fderiv ℝ (scalar ε ∘ (w : E d → ℝ)) x)‖ ≤
    ‖(InnerProductSpace.toDual ℝ (E d)).symm (fderiv ℝ (w : E d → ℝ) x)‖
  rw [hd,map_smul,norm_smul,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) hb

theorem energy_add (u v : TestFunction D ℝ ⊤) : energy (u+v) ≤ energy u + energy v := by
  change ‖H01_gradient D (testInH01Linear D (u+v))‖ ≤ _
  rw [map_add,map_add]
  exact norm_add_le _ _

theorem energy_smul (a : ℝ) (u : TestFunction D ℝ ⊤) : energy (a • u) = |a| * energy u := by
  change ‖H01_gradient D (testInH01Linear D (a • u))‖ = _
  rw [map_smul,map_smul,norm_smul,Real.norm_eq_abs]
  rfl

end RitzPk.PositiveTests
