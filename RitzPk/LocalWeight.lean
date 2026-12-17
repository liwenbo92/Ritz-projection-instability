import RitzPk.LocalRadial

/-!
# A regularized radial multiplier

For dimensions above two the additional logarithm will be absent.
In the plane it restores coercivity for the far part at the cost of
a single logarithm in the squared estimate.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.LocalEnergy
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter Metric InnerProductSpace
open scoped ENNReal Distributions Topology
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

def rho (a : E d) (R : ℝ) (x : E d) := R^2 + ‖x-a‖^2

def numer (R b t : ℝ) := 1 + b * (Real.log t - Real.log (R^2))

def factor (R b t : ℝ) := numer R b t / t

theorem rho_pos (a : E d) {R : ℝ} (hR : 0 < R) (x : E d) : 0 < rho a R x := by
  unfold rho
  positivity

theorem factor_diff (R b : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (factor R b) ((b-numer R b t)/t^2) t := by
  have h : HasDerivAt (numer R b) (b*t⁻¹) t :=
    (((Real.hasDerivAt_log ht.ne').sub_const (Real.log (R^2))).const_mul b).const_add 1
  have h' := h.div (hasDerivAt_id' t) ht.ne'
  rw [mul_assoc,inv_mul_cancel₀ ht.ne',mul_one,mul_one] at h'
  exact h'

theorem rho_diff (a : E d) (R : ℝ) (x : E d) :
    HasFDerivAt (rho a R) (2 • (innerSL ℝ (x-a))) x := by
  have h := ((hasFDerivAt_id x).sub_const a).norm_sq.const_add (R^2)
  simpa only [rho,id_eq,ContinuousLinearMap.comp_id] using! h

theorem regular (a : E d) {R : ℝ} (hR : 0 < R) (b : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => factor R b (rho a R x)) := by
  have h : ContDiff ℝ (⊤ : ℕ∞) (rho a R) :=
    contDiff_const.add ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))
  exact (contDiff_const.add (contDiff_const.mul
    ((h.log (fun x => (rho_pos a hR x).ne')).sub contDiff_const))).div h
      (fun x => (rho_pos a hR x).ne')

def test (u : TestFunction Ω ℝ ⊤) (a : E d) {R : ℝ} (hR : 0 < R) (b : ℝ) : Whole d :=
  ⟨fun x => u x * u x * factor R b (rho a R x),
    (u.contDiff.mul u.contDiff).mul (regular a hR b),
    (u.hasCompactSupport.mul_right (f' := (u : E d → ℝ))).mul_right (f' := fun x => factor R b (rho a R x)),subset_univ _⟩

def divergence (d : ℕ) (R b r : ℝ) :=
  let t := R^2+r^2
  (d:ℝ)*factor R b t + 2*r^2*((b-numer R b t)/t^2)

theorem radial_test (u : TestFunction Ω ℝ ⊤) (a : E d) {R : ℝ}
    (hR : 0 < R) (b : ℝ) (x : E d) :
    radial (test u a hR b) a x =
      (u x)^2 * divergence d R b ‖x-a‖ +
      2*u x*inner ℝ (gradient u x) (x-a) * factor R b (rho a R x) := by
  have hu := (u.contDiff.differentiable (by simp) x).hasFDerivAt
  have hf := (factor_diff R b (rho_pos a hR x)).comp_hasFDerivAt x (rho_diff a R x)
  have hd := (hu.mul hu).mul hf
  change HasFDerivAt (test u a hR b : E d → ℝ) _ x at hd
  rw [radial,hd.fderiv,inner_gradient_left]
  rw [show test u a hR b x = u x * u x * factor R b (rho a R x) from rfl]
  simp only [Pi.mul_apply,divergence,add_apply,smul_apply,
    smul_eq_mul,innerSL_apply_apply,real_inner_self_eq_norm_sq,
    Function.comp_apply]
  dsimp only [rho]
  ring

end RitzPk.LocalEnergy
