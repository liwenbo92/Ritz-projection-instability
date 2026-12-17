import RitzPk.Completion.Planar.BellmanFlow
import RitzPk.Completion.Planar.BellmanTrajectory
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter
open scoped BigOperators Topology Classical

variable {k : ℕ} {alpha : ℝ}

/-- A finite bilinear action is integrable on any continuous state path
whose complete coefficient vector decays exponentially.  The proof
integrates the actual finite coefficient expansion, not a replacement
quadratic form. -/
theorem stateAction_integrable_of_coefficient_exponential
    (A : RealAction (PlanarState k alpha)) (x : ℝ → PlanarState k alpha)
    (hcont : ∀ block a, Continuous (fun s => stateCoefficient (x s) block a))
    (C c : ℝ) (hC : 0 < C) (hc : 0 < c)
    (hbound : ∀ s, 0 ≤ s → ∀ block a,
      |stateCoefficient (x s) block a| ≤ C*Real.exp (-c*s)) :
    IntegrableOn (fun s => A (x s) (x s)) (Ici (0:ℝ)) := by
  have hint : IntegrableOn (fun s : ℝ => C^2*Real.exp (-2*c*s)) (Ici (0:ℝ)) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact (integrableOn_exp_mul_Ioi (show -2*c<0 by nlinarith) (0:ℝ)).const_mul (C^2)
  have hproduct (i j : StateCoefficientIndex k) : IntegrableOn
      (fun s => stateCoefficient (x s) i.1 i.2*stateCoefficient (x s) j.1 j.2)
      (Ici (0:ℝ)) := by
    apply hint.mono' ((hcont i.1 i.2).mul (hcont j.1 j.2)).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
    rw [Real.norm_eq_abs,Pi.mul_apply,abs_mul]
    calc
      _ ≤ (C*Real.exp (-c*s))*(C*Real.exp (-c*s)) :=
        mul_le_mul (hbound s hs i.1 i.2) (hbound s hs j.1 j.2)
          (abs_nonneg _) (mul_nonneg hC.le (Real.exp_pos _).le)
      _ = C^2*(Real.exp (-c*s)*Real.exp (-c*s)) := by ring
      _ = C^2*Real.exp ((-c*s)+(-c*s)) := by rw [Real.exp_add]
      _ = C^2*Real.exp (-2*c*s) := by congr 2; ring
  have hterm (i j : StateCoefficientIndex k) := (hproduct i j).mul_const
    (A (stateCoefficientGenerator k alpha i) (stateCoefficientGenerator k alpha j))
  have hsum := integrable_finsetSum Finset.univ (fun i _ =>
    integrable_finsetSum Finset.univ (fun j _ => hterm i j))
  simpa only [← stateAction_expand] using! hsum

/-- The original energy envelope controls every complete coefficient
with rate c, retaining the required rate 2c for squared quantities. -/
theorem coefficient_exponential_of_state_envelope
    (x v : ℝ → PlanarState k alpha) (C c : ℝ) (hC : 0 < C)
    (hbound : ∀ s, 0 ≤ s → stateSq (x s)+stateSq (v s) ≤ C^2*Real.exp (-2*c*s)) :
    ∀ s, 0 ≤ s → ∀ block a,
      |stateCoefficient (x s) block a| ≤ C*Real.exp (-c*s) := by
  intro s hs block a
  apply abs_le_of_sq_le_sq _ (mul_nonneg hC.le (Real.exp_pos _).le)
  have he : (C*Real.exp (-c*s))^2=C^2*Real.exp (-2*c*s) := by
    calc
      _ = C^2*(Real.exp (-c*s)*Real.exp (-c*s)) := by ring
      _ = C^2*Real.exp ((-c*s)+(-c*s)) := by rw [Real.exp_add]
      _ = C^2*Real.exp (-2*c*s) := by congr 2; ring
  rw [he]
  exact (stateCoefficient_square_le (x s) block a).trans
    ((le_add_of_nonneg_right (stateSq_nonneg (v s))).trans (hbound s hs))

namespace AttainedBellmanEquation
variable (hk : 0 < k) (E : AttainedBellmanEquation (alpha := alpha) hk)

/-- Pull back the actual complete running cost to the constructed linear
feedback graph.  This changes neither the cost nor the state space. -/
def feedbackRunningAction : RealAction (PlanarState k alpha) :=
  pullAction (fullRunningAction hk alpha)
    ((LinearMap.id : Module.End ℝ (PlanarState k alpha)).prod (E.feedback hk))

@[simp] theorem feedbackRunningAction_diagonal (x : PlanarState k alpha) :
    E.feedbackRunningAction hk x x=runningCost hk x (E.feedback hk x) :=
  fullRunningAction_diagonal hk x (E.feedback hk x)

theorem nullFlow_cost_integrable_of_envelope (x : PlanarState k alpha)
    (C c : ℝ) (hC : 0 < C) (hc : 0 < c)
    (hbound : ∀ s, 0 ≤ s →
      stateSq (E.nullFlow hk x s)+stateSq (E.feedback hk (E.nullFlow hk x s)) ≤
        C^2*Real.exp (-2*c*s)) :
    IntegrableOn (fun s => runningCost hk (E.nullFlow hk x s)
      (E.feedback hk (E.nullFlow hk x s))) (Ici (0:ℝ)) := by
  have hcont (block : Fin 4) (a : Exponent 1 k) :
      Continuous (fun s => stateCoefficient (E.nullFlow hk x s) block a) :=
    continuous_iff_continuousAt.mpr
      (fun s => (E.nullFlow_hasDerivAt hk x s block a).continuousAt)
  have h := stateAction_integrable_of_coefficient_exponential (E.feedbackRunningAction hk)
    (E.nullFlow hk x) hcont C c hC hc
    (coefficient_exponential_of_state_envelope (E.nullFlow hk x)
      (fun s => E.feedback hk (E.nullFlow hk x s)) C c hC hbound)
  simpa only [feedbackRunningAction_diagonal] using h

def trajectoryOfNullFlowEnvelope (x : PlanarState k alpha)
    (henvelope : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ s, 0 ≤ s →
      stateSq (E.nullFlow hk x s)+stateSq (E.feedback hk (E.nullFlow hk x s)) ≤
        C^2*Real.exp (-2*c*s)) : FullTrajectory (alpha := alpha) hk where
  state := E.nullFlow hk x
  velocity := fun s => E.feedback hk (E.nullFlow hk x s)
  legal := fun s _ => E.nullFlow_legal hk x s
  derivative := fun s _ => E.nullFlow_hasDerivAt hk x s
  velocity_continuous := fun block a => (E.nullFlow_velocity_continuous hk x block a).continuousOn
  exponential := henvelope
  integrable := by
    obtain ⟨C,c,hC,hc,hbound⟩ := henvelope
    exact E.nullFlow_cost_integrable_of_envelope hk x C c hC hc hbound

/-- This conditional final assembly isolates the one remaining analytic
step as an explicit inequality for the concrete operator-exponential
flow.  It does not constitute a proof of that inequality or of the
original physicalValueVerification_exists theorem. -/
def valueOfNullFlowEnvelope
    (henvelope : ∀ x : PlanarState k alpha, ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ s, 0 ≤ s → stateSq (E.nullFlow hk x s)+
        stateSq (E.feedback hk (E.nullFlow hk x s)) ≤ C^2*Real.exp (-2*c*s)) :
    FullBellmanValue (alpha := alpha) hk :=
  E.valueOfNullTrajectories hk (fun x =>
    ⟨E.trajectoryOfNullFlowEnvelope hk x (henvelope x),
      E.nullFlow_zero hk x,fun _ _ => rfl⟩)

@[simp] theorem valueOfNullFlowEnvelope_P
    (henvelope : ∀ x : PlanarState k alpha, ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ s, 0 ≤ s → stateSq (E.nullFlow hk x s)+
        stateSq (E.feedback hk (E.nullFlow hk x s)) ≤ C^2*Real.exp (-2*c*s)) :
    (E.valueOfNullFlowEnvelope hk henvelope).P=E.P := rfl

end AttainedBellmanEquation
end RitzPk.Completion.Planar
