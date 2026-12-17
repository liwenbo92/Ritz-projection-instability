import RitzPk.LoadV5Open
import Mathlib.Tactic
import RitzPk.V05Sources
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace RitzPk.CornerV5.Placing
open Finset RitzMain.Geometry.Collar
open scoped Classical Topology
variable {m : ℕ}
local notation "D" => Fin (m+2)
local notation "V" => EuclideanSpace ℝ D
local notation "J" => Option (Option (Fin (m+1)))

open RitzMain.Analysis.Sobolev RitzMain.Geometry MeasureTheory Filter
variable {ε : ℝ}

local notation "C" => _root_.Geometry.SimplicialComplex ℝ V
variable {r : ℝ} {K L : _root_.Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin (m+2)))}

open scoped Distributions ContDiff RealInnerProductSpace

variable {d : ℕ}
def bump (z : E d) (r : ℝ) (x : E d) := expNegInvGlue (r^2 - ‖x-z‖^2)

theorem bump_smooth (z : E d) (r : ℝ) : ContDiff ℝ (↑(⊤ : ℕ∞)) (bump z r) := by
  unfold bump
  exact expNegInvGlue.contDiff.comp (contDiff_const.sub ((contDiff_id.sub contDiff_const).norm_sq ℝ))

theorem bump_support (z : E d) {r : ℝ} (hr : 0 < r) :
    tsupport (bump z r) ⊆ Metric.closedBall z r := by
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro x hx
  rw [Metric.mem_closedBall,dist_eq_norm]
  by_contra! h
  exact hx (expNegInvGlue.zero_of_nonpos (by nlinarith))

def bumpTest (z : E d) {r : ℝ} (hr : 0 < r) (hb : Metric.closedBall z r ⊆ box d) :
    TestFunction (box d) ℝ ⊤ where
  toFun := bump z r
  contDiff' := bump_smooth z r
  hasCompactSupport' := (isCompact_closedBall z r).of_isClosed_subset
    (isClosed_tsupport _) (bump_support z hr)
  tsupport_subset' := (bump_support z hr).trans hb

theorem glue_deriv (u : ℝ) :
    HasDerivAt expNegInvGlue ((u⁻¹)^2 * expNegInvGlue u) u := by
  simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 u

theorem bump_grad (z x : E d) {r : ℝ} (hr : 0 < r)  :
    ∃ a : ℝ, 0 ≤ a ∧ (x ∈ Metric.ball z r → 0 < a) ∧ gradient (bump z r) x = a • (z-x) := by
  let b := r^2 - ‖x-z‖^2
  have hb : x ∈ Metric.ball z r → 0 < b := by
    intro hx
    rw [Metric.mem_ball,dist_eq_norm] at hx
    unfold b
    nlinarith [norm_nonneg (x-z)]
  have hi : HasFDerivAt (fun y : E d => y-z) (ContinuousLinearMap.id ℝ _) x :=
    (hasFDerivAt_id (𝕜:=ℝ) x).sub_const z
  have hq := (hi.norm_sq).const_sub (r^2)
  have h := (glue_deriv b).comp_hasFDerivAt x hq
  refine ⟨2*(b⁻¹^2*expNegInvGlue b),by have := expNegInvGlue.nonneg b; positivity,?_,?_⟩
  · intro hx
    have hp := hb hx
    have := expNegInvGlue.pos_of_pos hp
    positivity
  apply (InnerProductSpace.toDual ℝ (E d)).injective
  unfold gradient
  rw [LinearIsometryEquiv.apply_symm_apply,map_smul]
  change fderiv ℝ (expNegInvGlue ∘ (fun y : E d => r^2 - ‖y-z‖^2)) x = _
  rw [h.fderiv]
  ext y
  simp
  ring

theorem grad_off {f : E d → ℝ} {x : E d} (hx : x ∉ tsupport f) :
    gradient f x = 0 := by simp [gradient,fderiv_of_notMem_tsupport ℝ hx]

theorem room_box (k j : D) : room k j ⊆ box (m+2) := by
  intro x hx i
  exact ⟨hx.1 i,lt_of_le_of_lt (single_le_sum (f:=fun j => x j)
    (fun j _ => (hx.1 j).le) (mem_univ i)) hx.2.2.1⟩

end RitzPk.CornerV5.Placing
