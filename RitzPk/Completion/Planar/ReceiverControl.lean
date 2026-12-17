import RitzPk.Completion.Planar.ReceiverZeroChild
import RitzPk.Completion.Planar.ReceiverRestriction
import RitzPk.Completion.Planar.FiniteTrialRemainder

/-!
# Complete receiver control uniform over all PSD child loads

For fixed positive geometry, the actual receiver energy plus one
exterior anchor is a positive form on the complete matched field space.
The produced zero-child extension bounds the loaded minimizer uniformly
over every symmetric PSD child load. Finite-dimensional comparison then
controls all polynomial coefficients and the complete inner state.

The constants depend on the frozen degree and geometry. No assertion of
uniformity as u, eta, zeta or epsilon tend to zero is made. The exact
physical restriction and inner-coordinate identity are imported, so
these are controls of the actual receiver rather than a proxy space.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set
open RitzPk.PlanarGeometry
open scoped BigOperators Classical

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

def receiverExteriorAnchor (k : ℕ) (alpha : ℝ) (p : Parameters) :
    ReceiverFields k alpha p →ₗ[ℝ] ℝ where
  toFun U := lineValue (receiverExteriorTrace k alpha p U 0) 0
  map_add' U V := rfl
  map_smul' c U := rfl

def receiverAnchoredAction
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) :
    RealAction (ReceiverFields k alpha p) :=
  matchedEnergyAction (receiverCell_compact hsg)+
    pullAction scalarProductAction (receiverExteriorAnchor k alpha p)

@[simp] theorem receiverAnchoredAction_diagonal
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) (U : ReceiverFields k alpha p) :
    receiverAnchoredAction hsg U U=matchedEnergy U U+(receiverExteriorAnchor k alpha p U)^2 := by
  change matchedEnergy U U+receiverExteriorAnchor k alpha p U*
    receiverExteriorAnchor k alpha p U=_
  ring

theorem receiverAnchoredAction_symmetric
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) :
    actionSymmetric (receiverAnchoredAction (k := k) hsg) := by
  intro U V
  change matchedEnergy U V+receiverExteriorAnchor k alpha p U*receiverExteriorAnchor k alpha p V=
    matchedEnergy V U+receiverExteriorAnchor k alpha p V*receiverExteriorAnchor k alpha p U
  rw [matchedEnergy_symm U V,mul_comm]

theorem receiverAnchoredAction_positive
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) :
    actionPositive (receiverAnchoredAction (k := k) hsg) := by
  intro U hU
  rw [receiverAnchoredAction_diagonal]
  have hbare := matchedEnergy_self_nonneg U
  have hsquare := sq_nonneg (receiverExteriorAnchor k alpha p U)
  apply lt_of_le_of_ne (add_nonneg hbare hsquare)
  intro hz
  have hb : matchedEnergy U U=0 := by linarith
  have ha : receiverExteriorAnchor k alpha p U=0 := by nlinarith
  obtain ⟨c,hc⟩ := (matchedEnergy_kernel_constants (receiverCell_compact hsg)
    (receiverCell_interior_nonempty hsg) (receiverCells_connected hsg) U).mp hb
  have he : receiverExteriorAnchor k alpha p U=c := by
    change lineValue (receiverExteriorTrace k alpha p U 0) 0=c
    rw [receiverExteriorTrace_value,hc]
  have hc0 : c=0 := he.symm.trans ha
  apply hU
  ext i z
  exact (hc i z).trans hc0

def receiverZeroChildControlAction
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) :
    RealAction (ReceiverFields k alpha p) :=
  pullAction (matchedEnergyAction (degree := fun _ : Fin 8 => k) (receiverCell_compact hsg))
    (receiverZeroChildLift (k := k) hsg)+
    pullAction scalarProductAction (receiverExteriorAnchor k alpha p)

@[simp] theorem receiverZeroChildControlAction_diagonal
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) (U : ReceiverFields k alpha p) :
    receiverZeroChildControlAction hsg U U=
      matchedEnergy (receiverZeroChildLift hsg U) (receiverZeroChildLift hsg U)+
        (receiverExteriorAnchor k alpha p U)^2 := by
  rw [pow_two]
  rfl

theorem receiverFibreProjection_anchor (hk : 0 < k)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (A : RealAction (PlanarState k alpha)) (hA : actionPSD A)
    (U : ReceiverFields k alpha p) :
    receiverExteriorAnchor k alpha p (receiverFibreProjection hk hsg A hA U)=
      receiverExteriorAnchor k alpha p U :=
  congrArg (fun q : ReceiverExterior k => lineValue (q 0) 0)
    (receiverFibreProjection_trace hk hsg A hA U)

/-- One positive comparison constant is chosen before the child load,
the input field and its complete minimizing receiver. -/
theorem receiverFibreProjection_uniform_control (hk : 0 < k)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (A : RealAction (PlanarState k alpha))
      (_hAs : actionSymmetric A) (hA : actionPSD A) (U : ReceiverFields k alpha p),
      receiverAnchoredAction hsg (receiverFibreProjection hk hsg A hA U)
          (receiverFibreProjection hk hsg A hA U) ≤ C*receiverAnchoredAction hsg U U := by
  obtain ⟨C,hC,hbound⟩ := action_domination_exists
    (receiverAnchoredAction (k := k) hsg) (receiverZeroChildControlAction hsg)
    (receiverAnchoredAction_symmetric hsg) (receiverAnchoredAction_positive hsg)
  refine ⟨C,hC,?_⟩
  intro A hAs hA U
  have htrial := receiverFibreProjection_zeroChild_upper hk hsg A hAs hA U
  have hload := hA (receiverInnerState hk hsg (receiverFibreProjection hk hsg A hA U))
  have hcompare := hbound U
  rw [receiverZeroChildControlAction_diagonal] at hcompare
  rw [receiverLoadedAction_apply] at htrial
  rw [receiverAnchoredAction_diagonal,receiverFibreProjection_anchor]
  linarith

def receiverCoefficientLinear (k : ℕ) (alpha : ℝ) (p : Parameters)
    (i : Fin 8) (a : Exponent 2 k) : ReceiverFields k alpha p →ₗ[ℝ] ℝ where
  toFun U := (polynomialEvalEquiv 2 k).symm (U.val i) a
  map_add' U V := congrFun (map_add (polynomialEvalEquiv 2 k).symm (U.val i) (V.val i)) a
  map_smul' c U := congrFun (map_smul (polynomialEvalEquiv 2 k).symm c (U.val i)) a

def receiverCoefficientAction (k : ℕ) (alpha : ℝ) (p : Parameters) :
    RealAction (ReceiverFields k alpha p) :=
  ∑ i : Fin 8, ∑ a : Exponent 2 k,
    pullAction scalarProductAction (receiverCoefficientLinear k alpha p i a)

@[simp] theorem receiverCoefficientAction_diagonal (U : ReceiverFields k alpha p) :
    receiverCoefficientAction k alpha p U U=
      ∑ i : Fin 8, ∑ a : Exponent 2 k,
        ((polynomialEvalEquiv 2 k).symm (U.val i) a)^2 := by
  simp only [receiverCoefficientAction,LinearMap.sum_apply,pullAction_apply,
    pow_two]
  rfl

/-- The whole field coefficient vector is controlled. This is stronger
than control of selected endpoint samples and retains all bubbles. -/
theorem receiverFibreProjection_uniform_coefficients (hk : 0 < k)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (A : RealAction (PlanarState k alpha))
      (_hAs : actionSymmetric A) (hA : actionPSD A) (U : ReceiverFields k alpha p),
      (∑ i : Fin 8, ∑ a : Exponent 2 k,
        ((polynomialEvalEquiv 2 k).symm
          ((receiverFibreProjection hk hsg A hA U).val i) a)^2) ≤
        C*receiverAnchoredAction hsg U U := by
  obtain ⟨C,hC,hcontrol⟩ := receiverFibreProjection_uniform_control hk hsg
  obtain ⟨D,hD,hcoeff⟩ := action_domination_exists
    (receiverAnchoredAction (k := k) hsg) (receiverCoefficientAction k alpha p)
    (receiverAnchoredAction_symmetric hsg) (receiverAnchoredAction_positive hsg)
  refine ⟨D*C,by nlinarith,?_⟩
  intro A hAs hA U
  have h₁ := hcoeff (receiverFibreProjection hk hsg A hA U)
  rw [receiverCoefficientAction_diagonal] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (hcontrol A hAs hA U) (by linarith : 0 ≤ D)
  exact h₁.trans (by simpa only [mul_assoc] using h₂)

/-- All four original inner state blocks are controlled by a single
constant fixed before the PSD load. No higher-degree block is omitted. -/
theorem receiverFibreProjection_uniform_innerState (hk : 0 < k)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (A : RealAction (PlanarState k alpha))
      (_hAs : actionSymmetric A) (hA : actionPSD A) (U : ReceiverFields k alpha p),
      stateSq (receiverInnerState hk hsg (receiverFibreProjection hk hsg A hA U)) ≤
        C*receiverAnchoredAction hsg U U := by
  obtain ⟨C,hC,hcontrol⟩ := receiverFibreProjection_uniform_control hk hsg
  obtain ⟨D,hD,hstate⟩ := action_domination_exists
    (receiverAnchoredAction (k := k) hsg)
    (pullAction (trialStateCoefficientAction k alpha) (receiverInnerState hk hsg))
    (receiverAnchoredAction_symmetric hsg) (receiverAnchoredAction_positive hsg)
  refine ⟨D*C,by nlinarith,?_⟩
  intro A hAs hA U
  have h₁ := hstate (receiverFibreProjection hk hsg A hA U)
  simp only [pullAction_apply,trialStateCoefficientAction_diagonal] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (hcontrol A hAs hA U) (by linarith : 0 ≤ D)
  exact h₁.trans (by simpa only [mul_assoc] using h₂)

end RitzPk.Completion.Planar
