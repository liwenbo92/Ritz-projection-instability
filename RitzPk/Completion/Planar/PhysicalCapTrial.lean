import RitzPk.Completion.Planar.BellmanModes
import RitzPk.Response.ActionComparison

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Polynomial Set MeasureTheory
open scoped BigOperators Classical

variable {k : ℕ} {alpha : ℝ}

def physicalTrialCenter (alpha eta : ℝ) : ℝ := alpha+(1-alpha)*eta

def physicalTrialCommonVelocity (alpha eta : ℝ) :
    totalDegreeSpace 1 k →ₗ[ℝ] ℝ :=
  ((physicalTrialCenter alpha eta-alpha) • (lineEval k alpha)).comp
    (lineDerivativeLinear k)

def physicalTrialFLinear (hk : 0 < k) (alpha eta : ℝ) :
    Module.End ℝ (totalDegreeSpace 1 k) :=
  characteristicLinear hk (physicalTrialCenter alpha eta)-
    (lineConstantLinear k).comp (physicalTrialCommonVelocity alpha eta)

@[simp] theorem physicalTrialCommonVelocity_apply (eta : ℝ) (F : totalDegreeSpace 1 k) :
    physicalTrialCommonVelocity alpha eta F =
      (physicalTrialCenter alpha eta-alpha)*lineValue (lineDerivative F) alpha := rfl

@[simp] theorem physicalTrialFLinear_apply (hk : 0 < k) (eta : ℝ)
    (F : totalDegreeSpace 1 k) :
    physicalTrialFLinear hk alpha eta F =
      characteristicVelocity hk (physicalTrialCenter alpha eta) F-
        lineConstant k ((physicalTrialCenter alpha eta-alpha)*lineValue (lineDerivative F) alpha) := rfl

theorem physicalTrialFLinear_anchor (hk : 0 < k) (eta : ℝ) (F : totalDegreeSpace 1 k) :
    lineValue (physicalTrialFLinear hk alpha eta F) alpha = 0 := by
  change -(alpha*lineValue (lineDerivative F) alpha-
      physicalTrialCenter alpha eta*lineValue (lineDerivative F) alpha)-
    (physicalTrialCenter alpha eta-alpha)*lineValue (lineDerivative F) alpha = 0
  ring

/-- All regular blocks and every polynomial coefficient are retained. -/
def physicalTrialGenerator (hk : 0 < k) (alpha eta : ℝ) :
    Module.End ℝ (PlanarState k alpha) where
  toFun x := (⟨physicalTrialFLinear hk alpha eta x.1.val,
      physicalTrialFLinear_anchor hk eta x.1.val⟩,-x.2.1,-x.2.2.1,-x.2.2.2)
  map_add' x y := by
    apply Prod.ext
    · apply Subtype.ext
      exact (physicalTrialFLinear hk alpha eta).map_add _ _
    · exact Prod.ext (neg_add x.2.1 y.2.1)
        (Prod.ext (neg_add x.2.2.1 y.2.2.1) (neg_add x.2.2.2 y.2.2.2))
  map_smul' a x := by
    apply Prod.ext
    · apply Subtype.ext
      exact (physicalTrialFLinear hk alpha eta).map_smul a _
    · apply Prod.ext (smul_neg a x.2.1).symm
      exact Prod.ext (smul_neg a x.2.2.1).symm (smul_neg a x.2.2.2).symm

/-- Restoring the common physical velocity recovers the full prelimit
characteristic drift, including its constant coefficient. -/
theorem physicalTrial_raw_characteristic (hk : 0 < k) (eta : ℝ) (x : PlanarState k alpha) :
    (physicalTrialGenerator hk alpha eta x).1.val+
      lineConstant k (physicalTrialCommonVelocity alpha eta x.1.val) =
    characteristicVelocity hk (physicalTrialCenter alpha eta) x.1.val := by
  change (characteristicVelocity hk (physicalTrialCenter alpha eta) x.1.val-
    lineConstant k (physicalTrialCommonVelocity alpha eta x.1.val))+
      lineConstant k (physicalTrialCommonVelocity alpha eta x.1.val) = _
  abel

theorem physicalTrial_zero_eta_legal (hk : 0 < k) (x : PlanarState k alpha) :
    LegalVelocity hk x (physicalTrialGenerator hk alpha 0 x) := by
  change physicalTrialFLinear hk alpha 0 x.1.val = characteristicVelocity hk alpha x.1.val
  simp only [physicalTrialFLinear_apply,physicalTrialCenter,mul_zero,add_zero,
    sub_self,zero_mul]
  change characteristicVelocity hk alpha x.1.val-0 = _
  exact sub_zero _

theorem physicalTrialCenter_bounds (ha : 0 ≤ alpha) (ha' : alpha ≤ 1)
    (eta : ℝ) (heta : 0 ≤ eta) (heta' : eta ≤ 1) :
    0 ≤ physicalTrialCenter alpha eta ∧ physicalTrialCenter alpha eta ≤ 1 := by
  have hd : 0 ≤ 1-alpha := sub_nonneg.mpr ha'
  have h0 := mul_nonneg hd heta
  have h1 := mul_le_mul_of_nonneg_left heta' hd
  unfold physicalTrialCenter
  constructor <;> nlinarith

theorem linePolynomialOf_constant (a : ℝ) :
    linePolynomialOf (lineConstant k a) = C a := by
  apply polynomial_eq_of_all_evaluations
  intro t
  simp only [linePolynomialOf_eval,lineValue_constant,Polynomial.eval_C]

theorem lineL2Pair_eq_moment (p q : totalDegreeSpace 1 k) :
    lineL2Pair p q = RitzPk.Strip.moment (linePolynomialOf p*linePolynomialOf q) := by
  unfold lineL2Pair RitzPk.Strip.moment
  simp only [Polynomial.eval_mul,linePolynomialOf_eval]

/-- Exact polynomial integration by parts. The two endpoint terms have
their literal signs, including the left-endpoint factor xi. -/
theorem polynomial_trial_derivative_energy (xi : ℝ) (p : Polynomial ℝ) :
    2*RitzPk.Strip.moment (p*(-(p+(X-C xi)*derivative p))) =
      -RitzPk.Strip.moment (p*p)-(1-xi)*p.eval 1^2-xi*p.eval 0^2 := by
  have he : C (2:ℝ)*(p*(-(p+(X-C xi)*derivative p))) =
      C (-1:ℝ)*(p*p)-derivative ((X-C xi)*p*p) := by
    simp only [Polynomial.derivative_mul,Polynomial.derivative_sub,
      Polynomial.derivative_X,Polynomial.derivative_C,sub_zero,one_mul]
    norm_num [map_ofNat]
    ring
  have hm := congrArg RitzPk.Strip.moment he
  rw [RitzPk.Strip.moment_scale,RitzPk.Strip.moment_sub,
    RitzPk.Strip.moment_scale,RitzPk.Strip.moment_derivative] at hm
  simp only [Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,
    Polynomial.eval_C] at hm
  convert hm using 1 <;> ring

theorem physicalTrialF_derivative_polynomial (hk : 0 < k) (eta : ℝ)
    (F : totalDegreeSpace 1 k) :
    linePolynomialOf (lineDerivative (physicalTrialFLinear hk alpha eta F)) =
      -(linePolynomialOf (lineDerivative F)+
        (X-C (physicalTrialCenter alpha eta))*derivative (linePolynomialOf (lineDerivative F))) := by
  rw [linePolynomialOf_derivative,physicalTrialFLinear_apply,linePolynomialOf_sub,
    linePolynomialOf_characteristic,linePolynomialOf_constant]
  simp only [Polynomial.derivative_neg,Polynomial.derivative_sub,Polynomial.derivative_mul,
    Polynomial.derivative_X,Polynomial.derivative_C,one_mul,zero_mul,sub_zero,
    linePolynomialOf_derivative]
  ring

theorem physicalTrialF_derivative_energy (hk : 0 < k) (eta : ℝ)
    (F : totalDegreeSpace 1 k) :
    2*lineL2Pair (lineDerivative F) (lineDerivative (physicalTrialFLinear hk alpha eta F)) =
      -lineL2Pair (lineDerivative F) (lineDerivative F)-
        (1-physicalTrialCenter alpha eta)*lineValue (lineDerivative F) 1^2-
        physicalTrialCenter alpha eta*lineValue (lineDerivative F) 0^2 := by
  rw [lineL2Pair_eq_moment,physicalTrialF_derivative_polynomial]
  simpa only [lineL2Pair_eq_moment,linePolynomialOf_eval] using
    polynomial_trial_derivative_energy (physicalTrialCenter alpha eta)
      (linePolynomialOf (lineDerivative F))

def physicalTrialStorage (k : ℕ) (alpha : ℝ) : RealAction (PlanarState k alpha) :=
  pullAction (lineL2Action k) ((lineDerivativeLinear k).comp (stateBlockLinear k alpha 0))+
    pullAction (lineL2Action k) (stateBlockLinear k alpha 1)+
    pullAction (lineL2Action k) (stateBlockLinear k alpha 2)+
    pullAction (lineL2Action k) (stateBlockLinear k alpha 3)

theorem physicalTrialStorage_apply (x y : PlanarState k alpha) :
    physicalTrialStorage k alpha x y =
      lineL2Pair (lineDerivative x.1.val) (lineDerivative y.1.val)+
      lineL2Pair x.2.1.val y.2.1.val+lineL2Pair x.2.2.1.val y.2.2.1.val+
      lineL2Pair x.2.2.2.val y.2.2.2.val := rfl

theorem physicalTrialStorage_symmetric : actionSymmetric (physicalTrialStorage k alpha) := by
  intro x y
  simp only [physicalTrialStorage_apply]
  rw [lineL2Pair_symm (lineDerivative x.1.val),lineL2Pair_symm x.2.1.val,
    lineL2Pair_symm x.2.2.1.val,lineL2Pair_symm x.2.2.2.val]

theorem physicalTrialStorage_nonnegative : actionPSD (physicalTrialStorage k alpha) := by
  intro x
  exact add_nonneg (add_nonneg
    (add_nonneg (lineL2_nonneg (lineDerivative x.1.val)) (lineL2_nonneg x.2.1.val))
    (lineL2_nonneg x.2.2.1.val)) (lineL2_nonneg x.2.2.2.val)

/-- The actual F anchor removes its only derivative-energy kernel.
The q,c,H terms are the full L2 norms, with no omitted coefficients. -/
theorem physicalTrialStorage_eq_zero_iff (x : PlanarState k alpha) :
    physicalTrialStorage k alpha x x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hF := lineL2_nonneg (lineDerivative x.1.val)
    have hq := lineL2_nonneg x.2.1.val
    have hc := lineL2_nonneg x.2.2.1.val
    have hH := lineL2_nonneg x.2.2.2.val
    change lineL2Pair (lineDerivative x.1.val) (lineDerivative x.1.val)+
      lineL2Pair x.2.1.val x.2.1.val+lineL2Pair x.2.2.1.val x.2.2.1.val+
      lineL2Pair x.2.2.2.val x.2.2.2.val = 0 at h
    dsimp only [lineL2Pair] at h
    have eF : x.1 = 0 := by
      apply Subtype.ext
      exact line_eq_zero_of_derivative_zero_of_anchor x.1.val
        ((lineL2_eq_zero_iff (lineDerivative x.1.val)).mp (by linarith)) alpha x.1.property
    have eq : x.2.1 = 0 := Subtype.ext ((lineL2_eq_zero_iff x.2.1.val).mp (by linarith))
    have ec : x.2.2.1 = 0 := Subtype.ext ((lineL2_eq_zero_iff x.2.2.1.val).mp (by linarith))
    have eH : x.2.2.2 = 0 := Subtype.ext ((lineL2_eq_zero_iff x.2.2.2.val).mp (by linarith))
    exact Prod.ext eF (Prod.ext eq (Prod.ext ec eH))
  · rintro rfl
    simp only [map_zero,LinearMap.zero_apply]

theorem physicalTrialStorage_positive : actionPositive (physicalTrialStorage k alpha) := by
  intro x hx
  by_contra h
  exact hx ((physicalTrialStorage_eq_zero_iff x).mp
    (le_antisymm (le_of_not_gt h) (physicalTrialStorage_nonnegative x)))

theorem physicalTrialStorage_drift (hk : 0 < k) (eta : ℝ) (x : PlanarState k alpha) :
    2*physicalTrialStorage k alpha x (physicalTrialGenerator hk alpha eta x) =
      -lineL2Pair (lineDerivative x.1.val) (lineDerivative x.1.val)-
      (1-physicalTrialCenter alpha eta)*lineValue (lineDerivative x.1.val) 1^2-
      physicalTrialCenter alpha eta*lineValue (lineDerivative x.1.val) 0^2-
      2*(lineL2Pair x.2.1.val x.2.1.val+lineL2Pair x.2.2.1.val x.2.2.1.val+
        lineL2Pair x.2.2.2.val x.2.2.2.val) := by
  have hn (p : totalDegreeSpace 1 k) : lineL2Pair p (-p) = -lineL2Pair p p :=
    (lineL2Action k p).map_neg p
  change 2*(lineL2Pair (lineDerivative x.1.val)
    (lineDerivative (physicalTrialFLinear hk alpha eta x.1.val))+
    lineL2Pair x.2.1.val (-x.2.1.val)+lineL2Pair x.2.2.1.val (-x.2.2.1.val)+
    lineL2Pair x.2.2.2.val (-x.2.2.2.val)) = _
  rw [hn,hn,hn]
  linarith [physicalTrialF_derivative_energy (alpha := alpha) hk eta x.1.val]

/-- Strict dissipation is uniform for every center in the physical
interval, before the actual cap has been bounded. -/
theorem physicalTrialStorage_dissipation (hk : 0 < k)
    (ha : 0 ≤ alpha) (ha' : alpha ≤ 1) (eta : ℝ) (heta : 0 ≤ eta) (heta' : eta ≤ 1)
    (x : PlanarState k alpha) :
    2*physicalTrialStorage k alpha x (physicalTrialGenerator hk alpha eta x) ≤
      -physicalTrialStorage k alpha x x := by
  have hxi := physicalTrialCenter_bounds ha ha' eta heta heta'
  have hb0 := mul_nonneg hxi.1 (sq_nonneg (lineValue (lineDerivative x.1.val) 0))
  have hb1 := mul_nonneg (sub_nonneg.mpr hxi.2) (sq_nonneg (lineValue (lineDerivative x.1.val) 1))
  have hq := lineL2_nonneg x.2.1.val
  have hc := lineL2_nonneg x.2.2.1.val
  have hH := lineL2_nonneg x.2.2.2.val
  rw [physicalTrialStorage_drift,physicalTrialStorage_apply]
  dsimp only [lineL2Pair]
  linarith

end RitzPk.Completion.Planar
