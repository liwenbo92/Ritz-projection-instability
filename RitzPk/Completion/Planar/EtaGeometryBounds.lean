import RitzPk.Completion.Planar.FiniteTrialRemainder
import RitzPk.Completion.Planar.PhysicalScale

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set
open scoped BigOperators Classical

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

theorem physicalEdgeHeight_le_one (hp : Positive alpha p) (e : Fin 4) :
    physicalEdgeHeight alpha p.u p.eta e ≤ 1 := by
  have ha0 : 0 ≤ 1-alpha := by linarith [hp.alpha_lt]
  have ha1 : 1-alpha ≤ 1 := by linarith [hp.alpha_pos]
  have he0 : 0 ≤ p.eta := hp.eta_pos.le
  have he1 : p.eta ≤ 1 := by linarith [hp.eta_lt]
  have hu0 : 0 ≤ p.u := hp.u_pos.le
  have hu1 : 0 < 1-p.u := by linarith [hp.u_lt]
  have hr0 : 0 ≤ RitzPk.PlanarGeometry.s p.u+p.u := by
    unfold RitzPk.PlanarGeometry.s
    linarith [hp.u_pos]
  have hr1 : RitzPk.PlanarGeometry.s p.u+p.u ≤ 1 := by
    unfold RitzPk.PlanarGeometry.s
    linarith [hp.u_lt]
  rw [physicalEdgeHeight_formula hp]
  fin_cases e <;> dsimp
  · have h := mul_le_mul_of_nonneg_right ha1 he0
    linarith
  · have hn : alpha+(1-alpha)*p.eta*
        (1-(RitzPk.PlanarGeometry.s p.u+p.u)) ≤ 1 := by
      have h0 : (1-alpha)*p.eta*(1-(RitzPk.PlanarGeometry.s p.u+p.u)) ≤
          (1-alpha)*p.eta := by
        have h := mul_le_mul_of_nonneg_left
          (show 1-(RitzPk.PlanarGeometry.s p.u+p.u) ≤ 1 by linarith)
          (mul_nonneg ha0 he0)
        simpa only [mul_one] using h
      have h1 := mul_le_mul_of_nonneg_left he1 ha0
      nlinarith
    have hd : 0 < 1+(RitzPk.PlanarGeometry.s p.u+p.u)^2 := by positivity
    apply (div_le_iff₀ hd).mpr
    have h := mul_le_mul_of_nonneg_left hn hu0
    nlinarith [hp.u_lt,sq_nonneg (RitzPk.PlanarGeometry.s p.u+p.u)]
  · have hm : physicalLongHeightFactor alpha p.eta ≤ 1 := by
      unfold physicalLongHeightFactor
      nlinarith [hp.alpha_pos,mul_nonneg ha0 he0]
    apply (div_le_iff₀ (mul_pos (by norm_num) hu1)).mpr
    have h := mul_le_mul_of_nonneg_left hm (mul_nonneg (by norm_num : (0 : ℝ) ≤ 9) hu0)
    nlinarith [hp.u_lt]
  · have h := mul_le_mul_of_nonneg_right ha1 (sub_nonneg.mpr he1)
    linarith

/-- The reversed U convention is retained in the eta-affine center. -/
def etaCollarCenter (alpha u eta : ℝ) (e : Fin 4) : ℝ :=
  if e=1 then 1-physicalEdgeCenter alpha u eta e
  else physicalEdgeCenter alpha u eta e

theorem etaCollarCenter_eq_literal (hp : Positive alpha p) (e : Fin 4) :
    etaCollarCenter alpha p.u p.eta e=
      collarGeometricCenter (literalCollarEdge p e) (literalCollarDisplacement alpha p e) :=
  (literalCollar_center hp e).symm

theorem etaCollarCenter_affine (alpha u eta : ℝ) (e : Fin 4) :
    etaCollarCenter alpha u eta e=etaCollarCenter alpha u 0 e+
      eta*(etaCollarCenter alpha u 1 e-etaCollarCenter alpha u 0 e) := by
  unfold etaCollarCenter physicalEdgeCenter
  simp_rw [physicalEdgeTangentialNumerator_formula]
  fin_cases e <;> norm_num [physicalTrialCenter,div_eq_mul_inv] <;> ring

/-- Complete Euler-minus-center-derivative correction of the actual
normalized root edge, including the full short-block inverse scale. -/
def etaRootCorrectionLinear (hk : 0 < k) (alpha u eta : ℝ) (e : Fin 4) :
    PlanarState k alpha →ₗ[ℝ] totalDegreeSpace 1 k :=
  (lineEulerLinear hk-etaCollarCenter alpha u eta e • lineDerivativeLinear k).comp
    ((literalCollarTraceLinear hk alpha e).comp (shortScaleInv u))

@[simp] theorem etaRootCorrectionLinear_apply (hk : 0 < k) (u eta : ℝ)
    (e : Fin 4) (x : PlanarState k alpha) :
    etaRootCorrectionLinear hk alpha u eta e x=
      lineEuler hk (literalCollarTrace hk (shortScaleInv u x) e)-
        etaCollarCenter alpha u eta e •
          lineDerivative (literalCollarTrace hk (shortScaleInv u x) e) := rfl

theorem etaRootCorrectionLinear_affine (hk : 0 < k) (u eta : ℝ)
    (e : Fin 4) (x : PlanarState k alpha) :
    etaRootCorrectionLinear hk alpha u eta e x=
      etaRootCorrectionLinear hk alpha u 0 e x+
        eta • (etaRootCorrectionLinear hk alpha u 1 e x-
          etaRootCorrectionLinear hk alpha u 0 e x) := by
  simp only [etaRootCorrectionLinear_apply,etaCollarCenter_affine alpha u eta e,
    add_smul,mul_smul,sub_smul,smul_sub]
  abel

theorem etaRootCorrection_uniform_bound (hk : 0 < k) (u : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ eta : ℝ, 0 ≤ eta → eta ≤ 1 →
      ∀ x : PlanarState k alpha,
        (∑ e : Fin 4, coefficientSq (etaRootCorrectionLinear hk alpha u eta e x)) ≤
          C*stateSq x := by
  let A : RealAction (PlanarState k alpha) := ∑ e : Fin 4,
    ((2:ℝ) • pullAction (trialLineCoefficientAction k) (etaRootCorrectionLinear hk alpha u 0 e)+
      (2:ℝ) • pullAction (trialLineCoefficientAction k)
        (etaRootCorrectionLinear hk alpha u 1 e-etaRootCorrectionLinear hk alpha u 0 e))
  have hAs : actionSymmetric (trialLineCoefficientAction k) := by
    intro q r
    have hmul (a b : ℝ) : scalarProductAction a b = a*b := rfl
    simp only [trialLineCoefficientAction,LinearMap.sum_apply,pullAction_apply,hmul,mul_comm]
  have hA0 : actionPSD (trialLineCoefficientAction k) := by
    intro q
    simpa only [trialLineCoefficientAction_diagonal] using coefficientSq_nonneg q
  obtain ⟨C,hC,hbound⟩ := action_domination_exists (X := PlanarState k alpha) (trialStateCoefficientAction k alpha) A
    trialStateCoefficientAction_symmetric trialStateCoefficientAction_positive
  refine ⟨C,hC,?_⟩
  intro eta he he1 x
  have hsum : (∑ e : Fin 4, coefficientSq (etaRootCorrectionLinear hk alpha u eta e x)) ≤ A x x := by
    have hdiag : A x x=∑ e : Fin 4,
        (2*coefficientSq (etaRootCorrectionLinear hk alpha u 0 e x)+
          2*coefficientSq ((etaRootCorrectionLinear hk alpha u 1 e-
            etaRootCorrectionLinear hk alpha u 0 e) x)) := by
      simp only [A,LinearMap.sum_apply,LinearMap.add_apply,LinearMap.smul_apply,
        smul_eq_mul,pullAction_apply,trialLineCoefficientAction_diagonal]
    rw [hdiag]
    apply Finset.sum_le_sum
    intro e heU
    have h := trial_action_two_term_bound (trialLineCoefficientAction k) hAs hA0
      (etaRootCorrectionLinear hk alpha u 0 e x)
      ((etaRootCorrectionLinear hk alpha u 1 e-etaRootCorrectionLinear hk alpha u 0 e) x)
      eta he he1
    simpa only [trialLineCoefficientAction_diagonal,LinearMap.sub_apply,
      ← etaRootCorrectionLinear_affine hk u eta e x] using h
  exact hsum.trans (by simpa only [trialStateCoefficientAction_diagonal] using hbound x)

end RitzPk.Completion.Planar
