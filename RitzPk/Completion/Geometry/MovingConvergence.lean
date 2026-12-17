import RitzPk.Completion.Core.PolynomialGeometry
import RitzPk.Completion.Geometry.Approximation
import RitzPk.Analysis.AmbientPkRitz

/-! One physical ambient projection proves the fixed-input, transported-
input and pulled-back convergence conclusions. Geometry must construct
actual forward/back H01 maps and their strong transport limit; these are
now explicit MovingPolynomialExtras fields. The proofs below introduce
no new producer leaf and never identify the pulled-back isotropic Ritz
solve with the isotropic Ritz operator on the original domain. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion
open RitzMain.Analysis.Sobolev Set Filter
open RitzPk.Completion.Geometry
open scoped Topology

variable {d q k : ℕ} {Ω B : TopologicalSpace.Opens (E d)}
  {hd : 2 ≤ d} {C : StructuralConstants d B} {ell Λ ν : ℝ}
  {F : StrongFamily B k hd .nonnegative C ell Λ ν}

namespace MovingPolynomialExtras
variable (X : RitzPk.Completion.MovingPolynomialExtras Ω B q k hd C ell Λ ν F)

def fixedInput (u : H01 Ω) : H01 B := H01_inclusion X.ambientContains u

def transportedInput (u : H01 Ω) (J : ℕ) : H01 B :=
  H01_inclusion (F.inner J) ((X.transport J).map u)

def projectedTransported (u : H01 Ω) (J : ℕ) : H01 B :=
  (F.stage J).ambientOperator B (F.inner J) hd (X.transportedInput u J)

def computedTransported (u : H01 Ω) (J : ℕ) : H01 (F.stage J).trial.D :=
  (F.stage J).trial.ritz hd ((X.transport J).map u)

def pulledBack (u : H01 Ω) (J : ℕ) : H01 Ω :=
  X.backTransport J (X.computedTransported u J)

theorem projectedTransported_eq_extension (u : H01 Ω) (J : ℕ) :
    X.projectedTransported u J = H01_inclusion (F.inner J) (X.computedTransported u J) := by
  letI := (F.stage J).trial.finite
  exact ambientTrialRitz_on_stage_input (F.stage J).trial.D B (F.inner J)
    (F.stage J).trial.V hd (F.stage J).trial.bounded ((X.transport J).map u)

/-- The error is measured for zero-extended ORIGINAL-domain data, rather
than for every H01 input on the larger ambient ball. -/
theorem fixed_H01_convergence (hB : Bornology.IsBounded (B : Set (E d))) (u : H01 Ω) :
    Tendsto (fun J => ‖X.fixedInput u-
      (F.stage J).ambientOperator B (F.inner J) hd (X.fixedInput u)‖) atTop (𝓝 0) := by
  obtain ⟨K,hK,hbound⟩ := exists_H01_gradient_norm_equivalence hd B hB
  apply squeeze_zero (fun _ => norm_nonneg _)
    (fun J => (hbound (X.fixedInput u-(F.stage J).ambientOperator B (F.inner J) hd (X.fixedInput u))).2)
  simpa only [mul_zero] using! (X.fixedGradientConvergence u).const_mul K

theorem transported_gradient_convergence (u : H01 Ω) :
    Tendsto (fun J => ‖H01_gradient B (X.transportedInput u J-X.fixedInput u)‖) atTop (𝓝 0) := by
  apply squeeze_zero (fun _ => norm_nonneg _) (fun J => gradient_le_graph_norm B _)
  exact X.strongTransport u

/-- Stability plus approximation: the essential plus sign joins the two
errors. No identity between distinct physical bilinear forms is used. -/
theorem projectedTransported_gradient_bound (u : H01 Ω) (J : ℕ) :
    ‖H01_gradient B (X.projectedTransported u J-X.fixedInput u)‖ ≤
      ‖H01_gradient B (X.transportedInput u J-X.fixedInput u)‖ +
      ‖H01_gradient B (X.fixedInput u-
        (F.stage J).ambientOperator B (F.inner J) hd (X.fixedInput u))‖ := by
  letI := (F.stage J).trial.finite
  let P := (F.stage J).ambientOperator B (F.inner J) hd
  let f := X.fixedInput u
  let g := X.transportedInput u J
  have he : P g-f = P (g-f)+(P f-f) := by rw [map_sub]; abel
  change ‖H01_gradient B (P g-f)‖ ≤ _
  rw [he,map_add]
  calc
    _ ≤ ‖H01_gradient B (P (g-f))‖+‖H01_gradient B (P f-f)‖ := norm_add_le _ _
    _ ≤ ‖H01_gradient B (g-f)‖+‖H01_gradient B (P f-f)‖ := by
      refine add_le_add ?_ le_rfl
      exact innerFiniteTrialRitz_gradient_norm_le (F.stage J).trial.D B
        (F.inner J) (F.stage J).trial.V hd (F.stage J).trial.bounded (g-f)
    _ = _ := by
      simp only [map_sub]
      congr 1
      exact norm_sub_rev _ _

theorem projectedTransported_gradient_convergence (u : H01 Ω) :
    Tendsto (fun J => ‖H01_gradient B (X.projectedTransported u J-X.fixedInput u)‖)
      atTop (𝓝 0) := by
  apply squeeze_zero (fun _ => norm_nonneg _) (X.projectedTransported_gradient_bound u)
  simpa only [add_zero] using!
    (X.transported_gradient_convergence u).add (X.fixedGradientConvergence u)

theorem projectedTransported_H01_convergence
    (hB : Bornology.IsBounded (B : Set (E d))) (u : H01 Ω) :
    Tendsto (fun J => ‖X.projectedTransported u J-X.fixedInput u‖) atTop (𝓝 0) := by
  obtain ⟨K,hK,hbound⟩ := exists_H01_gradient_norm_equivalence hd B hB
  apply squeeze_zero (fun _ => norm_nonneg _)
    (fun J => (hbound (X.projectedTransported u J-X.fixedInput u)).2)
  simpa only [mul_zero] using (X.projectedTransported_gradient_convergence u).const_mul K

theorem transported_projection_error (hB : Bornology.IsBounded (B : Set (E d))) (u : H01 Ω) :
    Tendsto (fun J => ‖X.transportedInput u J-X.projectedTransported u J‖) atTop (𝓝 0) := by
  have hb (J : ℕ) : ‖X.transportedInput u J-X.projectedTransported u J‖ ≤
      ‖X.transportedInput u J-X.fixedInput u‖+‖X.projectedTransported u J-X.fixedInput u‖ := by
    calc
      _ = ‖(X.transportedInput u J-X.fixedInput u)-
        (X.projectedTransported u J-X.fixedInput u)‖ := by congr 1; abel
      _ ≤ _ := norm_sub_le _ _
  apply squeeze_zero (fun _ => norm_nonneg _) hb
  simpa only [add_zero] using! (X.strongTransport u).add (X.projectedTransported_H01_convergence hB u)

theorem computed_projection_error (hB : Bornology.IsBounded (B : Set (E d))) (u : H01 Ω) :
    Tendsto (fun J => ‖(X.transport J).map u-X.computedTransported u J‖) atTop (𝓝 0) := by
  have he (J : ℕ) : ‖(X.transport J).map u-X.computedTransported u J‖ =
      ‖X.transportedInput u J-X.projectedTransported u J‖ := by
    rw [X.projectedTransported_eq_extension u J]
    change _ = ‖H01_inclusion (F.inner J) ((X.transport J).map u)-
      H01_inclusion (F.inner J) (X.computedTransported u J)‖
    rw [← map_sub, (H01_inclusion (F.inner J)).norm_map]
  simpa only [he] using X.transported_projection_error hB u

theorem pulledBack_convergence (hB : Bornology.IsBounded (B : Set (E d))) (u : H01 Ω) :
    Tendsto (fun J => ‖X.pulledBack u J-u‖) atTop (𝓝 0) := by
  have hb (J : ℕ) : ‖X.pulledBack u J-u‖ ≤
      X.transportNormBound*‖(X.transport J).map u-X.computedTransported u J‖ := by
    have he : X.pulledBack u J-u = X.backTransport J
        (X.computedTransported u J-(X.transport J).map u) := by
      rw [map_sub, X.transport_leftInverse]
      rfl
    rw [he]
    have h := X.inverseNormBound J (X.computedTransported u J-(X.transport J).map u)
    rw [norm_sub_rev (X.computedTransported u J) ((X.transport J).map u)] at h
    exact h
  apply squeeze_zero (fun _ => norm_nonneg _) hb
  simpa only [mul_zero] using! (X.computed_projection_error hB u).const_mul X.transportNormBound

/-- The actual computed operator still solves the ordinary isotropic
problem on its own domain. Pulling it back produces a different operator. -/
theorem computedTransported_variational (u : H01 Ω) (J : ℕ) (v : (F.stage J).trial.V) :
    H01_dirichlet (F.stage J).trial.D (X.computedTransported u J) v =
      H01_dirichlet (F.stage J).trial.D ((X.transport J).map u) v :=
  (F.stage J).trial.ritz_variational hd ((X.transport J).map u) v

end MovingPolynomialExtras
end RitzPk.Completion
