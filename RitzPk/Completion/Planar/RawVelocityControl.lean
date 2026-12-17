import RitzPk.Completion.Planar.SourceMidpointTransport
import RitzPk.Completion.Planar.FiniteTrialRemainder
import RitzPk.Completion.Planar.PhysicalScale
import RitzPk.Polynomial.FaceTrace

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set
open scoped BigOperators Classical

variable {k : ℕ} {alpha : ℝ}

/-- Four complete physical edge polynomials with the one common raw
constant retained, using the inherited short-block normalization. -/
def rawVelocityEdgeLinear (hk : 0 < k) (alpha u : ℝ) (e : Fin 4) :
    (PlanarState k alpha × ℝ) →ₗ[ℝ] totalDegreeSpace 1 k :=
  (literalCollarPolynomialLinear k e).comp
    (((physicalTrialEdgeTraceLinear hk alpha e).comp (shortScaleInv u)).comp
      (LinearMap.fst ℝ _ _)+(lineConstantLinear k).comp (LinearMap.snd ℝ _ _))

@[simp] theorem rawVelocityEdgeLinear_apply (hk : 0 < k) (u : ℝ)
    (e : Fin 4) (z : PlanarState k alpha × ℝ) :
    rawVelocityEdgeLinear hk alpha u e z=
      literalCollarPolynomial e
        (physicalTrialEdgeTrace hk (shortScaleInv u z.1) e+lineConstant k z.2) := rfl

def rawVelocityTraceLinear (hk : 0 < k) (alpha u : ℝ) :
    (PlanarState k alpha × ℝ) →ₗ[ℝ] (Fin 4 → totalDegreeSpace 1 k) where
  toFun z e := rawVelocityEdgeLinear hk alpha u e z
  map_add' z w := by
    funext e
    exact map_add (rawVelocityEdgeLinear hk alpha u e) z w
  map_smul' a z := by
    funext e
    exact map_smul (rawVelocityEdgeLinear hk alpha u e) a z

theorem rawVelocity_literal_involutive (e : Fin 4) (q : totalDegreeSpace 1 k) :
    literalCollarPolynomial e (literalCollarPolynomial e q)=q := by
  by_cases he : e=1
  · simp only [literalCollarPolynomial,he,if_pos,lineReverse_involutive]
  · simp [literalCollarPolynomial,he]

/-- The raw constant is recovered first; no edge is independently
anchored and no short-side polynomial coordinate is dropped. -/
theorem rawVelocityTraceLinear_injective (hk : 0 < k) {u : ℝ} (hu : 0 < u) :
    Function.Injective (rawVelocityTraceLinear hk alpha u) := by
  intro z w h
  have hF := congrArg (fun f : Fin 4 → totalDegreeSpace 1 k => lineValue (f 0) alpha) h
  change lineValue z.1.1.val alpha+z.2=lineValue w.1.1.val alpha+w.2 at hF
  have hzAnchor : lineValue z.1.1.val alpha=0 := z.1.1.property
  have hwAnchor : lineValue w.1.1.val alpha=0 := w.1.1.property
  have hc : z.2=w.2 := by simpa only [hzAnchor,hwAnchor,zero_add] using hF
  have hedge (e : Fin 4) :
      physicalTrialEdgeTrace hk (shortScaleInv u z.1) e=
        physicalTrialEdgeTrace hk (shortScaleInv u w.1) e := by
    have he := congrFun h e
    change literalCollarPolynomial e
      (physicalTrialEdgeTrace hk (shortScaleInv u z.1) e+lineConstant k z.2)=
        literalCollarPolynomial e
          (physicalTrialEdgeTrace hk (shortScaleInv u w.1) e+lineConstant k w.2) at he
    have hi := congrArg (literalCollarPolynomial e) he
    simp only [rawVelocity_literal_involutive] at hi
    rw [hc] at hi
    exact add_right_cancel hi
  have hs : shortScaleInv u z.1=shortScaleInv u w.1 := by
    apply (planarTraceLinearEquiv hk).symm.injective
    apply edgePolynomial_ext
    intro e
    exact hedge e
  have hv : z.1=w.1 := by
    have hi := congrArg (shortScale u) hs
    simpa only [(shortScale_inverse u hu z.1).1,
      (shortScale_inverse u hu w.1).1] using hi
  exact Prod.ext hv hc

def rawVelocityCoefficientAction (hk : 0 < k) (alpha u : ℝ) :
    RealAction (PlanarState k alpha × ℝ) :=
  ∑ e : Fin 4, pullAction (trialLineCoefficientAction k) (rawVelocityEdgeLinear hk alpha u e)

@[simp] theorem rawVelocityCoefficientAction_diagonal (hk : 0 < k) (u : ℝ)
    (z : PlanarState k alpha × ℝ) :
    rawVelocityCoefficientAction hk alpha u z z=
      ∑ e : Fin 4, coefficientSq (rawVelocityEdgeLinear hk alpha u e z) := by
  simp only [rawVelocityCoefficientAction,LinearMap.sum_apply,pullAction_apply,
    trialLineCoefficientAction_diagonal]

theorem rawVelocityCoefficientAction_symmetric (hk : 0 < k) (u : ℝ) :
    actionSymmetric (rawVelocityCoefficientAction hk alpha u) := by
  intro z w
  have hmul (a b : ℝ) : scalarProductAction a b = a*b := rfl
  simp only [rawVelocityCoefficientAction,trialLineCoefficientAction,
    LinearMap.sum_apply,pullAction_apply,hmul,mul_comm]

theorem rawVelocityCoefficientAction_positive (hk : 0 < k) {u : ℝ} (hu : 0 < u) :
    actionPositive (rawVelocityCoefficientAction hk alpha u) := by
  intro z hz
  rw [rawVelocityCoefficientAction_diagonal]
  by_contra h
  have hzero : (∑ e : Fin 4, coefficientSq (rawVelocityEdgeLinear hk alpha u e z))=0 :=
    le_antisymm (le_of_not_gt h)
      (Finset.sum_nonneg (fun _ _ => coefficientSq_nonneg _))
  have he (e : Fin 4) : rawVelocityEdgeLinear hk alpha u e z=0 :=
    (coefficientSq_eq_zero_iff _).mp
      ((Finset.sum_eq_zero_iff_of_nonneg
        (fun e _ => coefficientSq_nonneg (rawVelocityEdgeLinear hk alpha u e z))).mp hzero e
          (Finset.mem_univ e))
  apply hz
  apply rawVelocityTraceLinear_injective hk hu
  rw [map_zero]
  funext e
  exact he e

/-- The comparison is fixed before epsilon, the physical model, or the
raw constant. It retains every original F,q,c,H coordinate. -/
theorem rawVelocity_stateSq_bound (hk : 0 < k) {u : ℝ} (hu : 0 < u) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (v : PlanarState k alpha) (c : ℝ),
      stateSq v ≤ C*∑ e : Fin 4, coefficientSq (rawVelocityEdgeLinear hk alpha u e (v,c)) := by
  obtain ⟨C,hC,hbound⟩ := action_domination_exists (X := PlanarState k alpha × ℝ)
    (rawVelocityCoefficientAction hk alpha u)
    (pullAction (trialStateCoefficientAction k alpha)
      (LinearMap.fst ℝ (PlanarState k alpha) ℝ))
    (rawVelocityCoefficientAction_symmetric hk u)
    (rawVelocityCoefficientAction_positive hk hu)
  refine ⟨C,hC,fun v c => ?_⟩
  simpa only [pullAction_apply,trialStateCoefficientAction_diagonal,
    rawVelocityCoefficientAction_diagonal] using! hbound (v,c)

/-- The fixed affine top edge of the reference strip. -/
def rawVelocityTopAffine : E 1 →ᵃ[ℝ] E 2 :=
  (AffineMap.lineMap (stripPoint 0 1) (stripPoint 1 1)).comp
    (traceCoordinate (0 : Fin 1)).toAffineMap

@[simp] theorem rawVelocityTopAffine_linePoint (t : ℝ) :
    rawVelocityTopAffine (linePoint t)=stripPoint t 1 := by
  ext i
  fin_cases i <;>
    simp [rawVelocityTopAffine,AffineMap.lineMap_apply,traceCoordinate,
      linePoint,stripPoint,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]

def rawVelocityTopPolynomial (k : ℕ) :
    totalDegreeSpace 2 k →ₗ[ℝ] totalDegreeSpace 1 k := polynomialTrace rawVelocityTopAffine

@[simp] theorem rawVelocityTopPolynomial_value (q : totalDegreeSpace 2 k) (t : ℝ) :
    lineValue (rawVelocityTopPolynomial k q) t=q.val (stripPoint t 1) := by
  change q.val (rawVelocityTopAffine (linePoint t))=_
  rw [rawVelocityTopAffine_linePoint]

def rawVelocityPlaneCoefficientLinear (k : ℕ) (a : Exponent 2 k) :
    totalDegreeSpace 2 k →ₗ[ℝ] ℝ where
  toFun q := (polynomialEvalEquiv 2 k).symm q a
  map_add' q r := by simp only [map_add,Pi.add_apply]
  map_smul' c q := by simp only [map_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]

def rawVelocityPlaneCoefficientAction (k : ℕ) : RealAction (totalDegreeSpace 2 k) :=
  ∑ a : Exponent 2 k, pullAction scalarProductAction (rawVelocityPlaneCoefficientLinear k a)

@[simp] theorem rawVelocityPlaneCoefficientAction_diagonal (q : totalDegreeSpace 2 k) :
    rawVelocityPlaneCoefficientAction k q q=
      ∑ a : Exponent 2 k, ((polynomialEvalEquiv 2 k).symm q a)^2 := by
  simp only [rawVelocityPlaneCoefficientAction,LinearMap.sum_apply,pullAction_apply,
    scalarProductAction,rawVelocityPlaneCoefficientLinear,pow_two] <;> rfl

theorem rawVelocityPlaneCoefficientAction_symmetric (k : ℕ) :
    actionSymmetric (rawVelocityPlaneCoefficientAction k) := by
  intro q r
  simp only [rawVelocityPlaneCoefficientAction,LinearMap.sum_apply,pullAction_apply,
    scalarProductAction]
  apply Finset.sum_congr rfl
  intro a ha
  exact mul_comm _ _

theorem rawVelocityPlaneCoefficientAction_positive (k : ℕ) :
    actionPositive (rawVelocityPlaneCoefficientAction k) := by
  intro q hq
  rw [rawVelocityPlaneCoefficientAction_diagonal]
  by_contra h
  have hzero : (∑ a : Exponent 2 k, ((polynomialEvalEquiv 2 k).symm q a)^2)=0 :=
    le_antisymm (le_of_not_gt h) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  apply hq
  apply (polynomialEvalEquiv 2 k).symm.injective
  have hc : (polynomialEvalEquiv 2 k).symm q=0 := by
    funext a
    exact sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg
        (fun a _ => sq_nonneg ((polynomialEvalEquiv 2 k).symm q a))).mp hzero a
          (Finset.mem_univ a))
  simpa only [map_zero] using hc

/-- Restriction to the fixed whole top edge is bounded in complete
polynomial coefficients. This constant depends only on k. -/
theorem rawVelocity_top_coefficient_bound (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ q : totalDegreeSpace 2 k,
      coefficientSq (rawVelocityTopPolynomial k q) ≤
        C*∑ a : Exponent 2 k, ((polynomialEvalEquiv 2 k).symm q a)^2 := by
  letI := totalDegreeSpace_finiteDimensional 2 k
  obtain ⟨C,hC,hbound⟩ := action_domination_exists (X := totalDegreeSpace 2 k)
    (rawVelocityPlaneCoefficientAction k)
    (pullAction (trialLineCoefficientAction k) (rawVelocityTopPolynomial k))
    (rawVelocityPlaneCoefficientAction_symmetric k)
    (rawVelocityPlaneCoefficientAction_positive k)
  refine ⟨C,hC,fun q => ?_⟩
  simpa only [pullAction_apply,trialLineCoefficientAction_diagonal,
    rawVelocityPlaneCoefficientAction_diagonal] using hbound q

namespace PhysicalModel
variable {p : Parameters} (R : PhysicalModel alpha p) (hk : 0 < k)

/-- The top restriction is the actual full raw velocity polynomial,
including its one restored common physical constant. -/
theorem sourceMidpoint_top_polynomial (U : R.geometry.Gauge R.traceGeometry k) (e : Fin 4) :
    rawVelocityTopPolynomial k ((R.sourceMidpointField hk U e).cell 3)=
      R.retainedRawCentralVelocity hk U e := by
  apply linePolynomial_eq_of_Icc
  intro t ht
  rw [rawVelocityTopPolynomial_value]
  exact R.sourceMidpointDeviation_top hk U e t ht

end PhysicalModel

/-- One reference-polynomial constant works for every physical model,
all four edges, and every full gauge field. The comparison retains all
four source-midpoint cells and all of their degree-k coefficients. -/
theorem retainedRawVelocity_midpoint_coefficient_bound (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (alpha : ℝ) (p : Parameters) (R : PhysicalModel alpha p)
      (hk : 0 < k) (U : R.geometry.Gauge R.traceGeometry k),
      (∑ e : Fin 4, coefficientSq (R.retainedRawCentralVelocity hk U e)) ≤
        C*(∑ e : Fin 4, ∑ j : Fin 4, ∑ a : Exponent 2 k,
          ((polynomialEvalEquiv 2 k).symm ((R.sourceMidpointField hk U e).cell j) a)^2) := by
  obtain ⟨C,hC,hbound⟩ := rawVelocity_top_coefficient_bound k
  have hC0 : 0 ≤ C := le_trans zero_le_one hC
  refine ⟨C,hC,?_⟩
  intro alpha p R hk U
  calc
    _ ≤ ∑ e : Fin 4, C*(∑ a : Exponent 2 k,
        ((polynomialEvalEquiv 2 k).symm ((R.sourceMidpointField hk U e).cell 3) a)^2) := by
      apply Finset.sum_le_sum
      intro e he
      rw [← R.sourceMidpoint_top_polynomial hk U e]
      exact hbound ((R.sourceMidpointField hk U e).cell 3)
    _ ≤ ∑ e : Fin 4, C*(∑ j : Fin 4, ∑ a : Exponent 2 k,
        ((polynomialEvalEquiv 2 k).symm ((R.sourceMidpointField hk U e).cell j) a)^2) := by
      apply Finset.sum_le_sum
      intro e he
      apply mul_le_mul_of_nonneg_left _ hC0
      exact Finset.single_le_sum
        (fun j _ => Finset.sum_nonneg (fun a _ => sq_nonneg
          ((polynomialEvalEquiv 2 k).symm ((R.sourceMidpointField hk U e).cell j) a)))
        (Finset.mem_univ (3 : Fin 4))
    _ = _ := by rw [← Finset.mul_sum]

end RitzPk.Completion.Planar
