import RitzPk.Completion.Planar.VelocitySourceBoundary

/-!
# The actual minimizer's whole endpoint-zero source boundary

Each source edge is the image of one fixed short side of the full
midpoint strip. The four original cut owners stay independent. For a
zero-root field, its whole exterior polynomial divided by epsilon is
therefore an exact fixed trace of its complete midpoint deviation.

A positive coefficient action bounds that trace and its endpoint-zero
part, uniformly before every physical parameter. Combining the actual
current-control difference estimate with the complete sharp-trial Taylor
remainder gives an epsilon-small squared norm for the actual minimizing
endpoint-zero boundary divided by epsilon. The actual energy and full
control size remain explicit. No local receiver solve, divided satellite
remainder or physical source row is inferred in this module.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set
open RitzPk.PlanarGeometry
open scoped BigOperators Classical

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

def lineEndpointRemainderLinear (hk : 0 < k) : Module.End ℝ (totalDegreeSpace 1 k) where
  toFun := lineEndpointRemainder hk
  map_add' f g := by
    apply lineValue_injective
    funext t
    simp only [lineEndpointRemainder,lineValue_sub,lineValue_add,lineEndpointAffine_value]
    ring
  map_smul' c f := by
    apply lineValue_injective
    funext t
    simp only [lineEndpointRemainder,lineValue_sub,lineValue_smul,lineEndpointAffine_value,
      smul_eq_mul,RingHom.id_apply]
    ring

theorem receiverCornerRemainder_exterior (hk : 0 < k)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (U : ReceiverFields k alpha p) (e : Fin 4) :
    receiverExteriorTrace k alpha p (receiverCornerRemainder hk hsg U) e=
      lineEndpointRemainderLinear hk (receiverExteriorTrace k alpha p U e) := by
  exact receiverCornerRemainder_exterior_formula hk hsg U e

def receiverBoundaryMidpointEdge : Fin 4 → Fin 4 := ![0,0,3,3]
def receiverBoundaryMidpointCell : Fin 4 → Fin 4 := ![3,2,0,1]

def receiverBoundaryMidpointPoint (e : Fin 4) (t : ℝ) : E 2 :=
  stripPoint (receiverBoundaryBase e) (![1-t/2,(1-t)/2,t/2,(1+t)/2] e)

def receiverBoundaryMidpointAffine (e : Fin 4) : E 1 →ᵃ[ℝ] E 2 :=
  (AffineMap.lineMap (receiverBoundaryMidpointPoint e 0)
    (receiverBoundaryMidpointPoint e 1)).comp (traceCoordinate (0 : Fin 1)).toAffineMap

theorem receiverBoundaryMidpointAffine_value (e : Fin 4) (t : ℝ) :
    receiverBoundaryMidpointAffine e (linePoint t)=receiverBoundaryMidpointPoint e t := by
  ext a
  fin_cases e <;> fin_cases a <;>
    simp [receiverBoundaryMidpointAffine,receiverBoundaryMidpointPoint,receiverBoundaryBase,
      traceCoordinate,linePoint,stripPoint,AffineMap.lineMap_apply_module] <;> ring

theorem receiverBoundaryMidpoint_owner (e : Fin 4) :
    sourceMidpointOwner (receiverBoundaryMidpointEdge e) (receiverBoundaryMidpointCell e)=
      receiverBoundaryOwner e := by
  fin_cases e <;> rfl

/-- Exact physical map of each whole short side. Unlike the old uncut
material coordinates, this identity has no 1/(1-epsilon) denominator. -/
theorem receiverBoundaryMidpoint_map (alpha : ℝ) (p : Parameters) (e : Fin 4) (t : ℝ) :
    sourceMidpointMap alpha p (receiverBoundaryMidpointEdge e) (receiverBoundaryMidpointCell e)
      (receiverBoundaryMidpointPoint e t)=receiverSourceEdgePoint alpha p e t := by
  rw [sourceMidpointMap_value]
  ext a
  fin_cases e <;> fin_cases a <;>
    simp [receiverBoundaryMidpointEdge,receiverBoundaryMidpointCell,
      receiverBoundaryMidpointPoint,receiverBoundaryBase,receiverSourceEdgePoint,
      receiverSourceVertex,sourceMidpointShear,sourceMidpointShearConstant,
      sourceMidpointShearT,sourceMidpointShearR,literalCollarStart,literalCollarEdge,
      literalCollarDisplacement,literalCollarVertices,cutWeight,cutMinus,cutPlus,
      centralChild,PlanarGeometry.center,parent,s,ofPoint,stripPoint,PiLp.add_apply,PiLp.sub_apply,
      PiLp.smul_apply,smul_eq_mul] <;> ring

def receiverBoundaryMidpointTrace (k : ℕ) (e : Fin 4) :
    totalDegreeSpace 2 k →ₗ[ℝ] totalDegreeSpace 1 k :=
  polynomialTrace (receiverBoundaryMidpointAffine e)

theorem receiverBoundaryMidpointTrace_value (f : totalDegreeSpace 2 k) (e : Fin 4) (t : ℝ) :
    lineValue (receiverBoundaryMidpointTrace k e f) t=f.val (receiverBoundaryMidpointPoint e t) := by
  change f.val (receiverBoundaryMidpointAffine e (linePoint t))=_
  rw [receiverBoundaryMidpointAffine_value]

def sourceBoundaryPlaneCoefficient (k : ℕ) (a : Exponent 2 k) :
    totalDegreeSpace 2 k →ₗ[ℝ] ℝ :=
  (LinearMap.proj a).comp (polynomialEvalEquiv 2 k).symm.toLinearMap

def sourceBoundaryPlaneCoefficientAction (k : ℕ) : RealAction (totalDegreeSpace 2 k) :=
  ∑ a : Exponent 2 k, pullAction scalarProductAction (sourceBoundaryPlaneCoefficient k a)

theorem sourceBoundaryPlaneCoefficientAction_diagonal (f : totalDegreeSpace 2 k) :
    sourceBoundaryPlaneCoefficientAction k f f=
      ∑ a : Exponent 2 k, ((polynomialEvalEquiv 2 k).symm f a)^2 := by
  simp only [sourceBoundaryPlaneCoefficientAction,LinearMap.sum_apply,pullAction_apply,pow_two]
  rfl

theorem sourceBoundaryPlaneCoefficientAction_symmetric :
    actionSymmetric (sourceBoundaryPlaneCoefficientAction k) := by
  intro f g
  simp only [sourceBoundaryPlaneCoefficientAction,LinearMap.sum_apply,pullAction_apply,
    scalarProductAction]
  apply Finset.sum_congr rfl
  intro a ha
  exact mul_comm _ _

theorem sourceBoundaryPlaneCoefficientAction_positive :
    actionPositive (sourceBoundaryPlaneCoefficientAction k) := by
  intro f hf
  rw [sourceBoundaryPlaneCoefficientAction_diagonal]
  by_contra h
  have hz : (∑ a : Exponent 2 k, ((polynomialEvalEquiv 2 k).symm f a)^2)=0 :=
    le_antisymm (le_of_not_gt h) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hc : (polynomialEvalEquiv 2 k).symm f=0 := by
    funext a
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ =>
      sq_nonneg ((polynomialEvalEquiv 2 k).symm f b))).mp hz a (Finset.mem_univ a)
    exact sq_eq_zero_iff.mp hterm
  apply hf
  apply (polynomialEvalEquiv 2 k).symm.injective
  simpa only [map_zero] using hc

/-- Every fixed trace coefficient is controlled; the constant depends
only on the degree and the four fixed midpoint edge maps. -/
theorem receiverBoundaryMidpoint_remainder_coefficient_bound (hk : 0 < k) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ e : Fin 4, ∀ f : totalDegreeSpace 2 k,
      coefficientSq (lineEndpointRemainderLinear hk (receiverBoundaryMidpointTrace k e f)) ≤
        C*∑ a : Exponent 2 k, ((polynomialEvalEquiv 2 k).symm f a)^2 := by
  letI := totalDegreeSpace_finiteDimensional 2 k
  have hlocal (e : Fin 4) := action_domination_exists
    (sourceBoundaryPlaneCoefficientAction k)
    (pullAction (trialLineCoefficientAction k)
      ((lineEndpointRemainderLinear hk).comp (receiverBoundaryMidpointTrace k e)))
    sourceBoundaryPlaneCoefficientAction_symmetric sourceBoundaryPlaneCoefficientAction_positive
  choose C hC hbound using hlocal
  let B : ℝ := ∑ e : Fin 4, C e
  have hle (e : Fin 4) : C e ≤ B :=
    Finset.single_le_sum (fun j _ => le_trans zero_le_one (hC j)) (Finset.mem_univ e)
  refine ⟨B,(hC 0).trans (hle 0),?_⟩
  intro e f
  have h := hbound e f
  simp only [pullAction_apply,LinearMap.comp_apply,trialLineCoefficientAction_diagonal,
    sourceBoundaryPlaneCoefficientAction_diagonal] at h
  exact h.trans (mul_le_mul_of_nonneg_right (hle e) (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))

namespace PhysicalModel
variable (R : PhysicalModel alpha p) (hk : 0 < k)

theorem receiverRestriction_exterior_midpoint
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (U : R.geometry.Gauge R.traceGeometry k) (e : Fin 4) :
    receiverExteriorTrace k alpha p (R.receiverRestriction k U) e=
      receiverBoundaryMidpointTrace k e (R.sourceMidpointPolynomial U
        (receiverBoundaryMidpointEdge e) (receiverBoundaryMidpointCell e)) := by
  apply linePolynomial_eq_of_Icc
  intro t ht
  rw [R.receiverRestriction_exterior_retained hsg U e t ht,receiverBoundaryMidpointTrace_value]
  change (U.val.val (R.frameIndex (retainedFrameIndex (receiverBoundaryOwner e)))).val _=
    (U.val.val (R.frameIndex (retainedFrameIndex (sourceMidpointOwner
      (receiverBoundaryMidpointEdge e) (receiverBoundaryMidpointCell e))))).val
        (sourceMidpointMap alpha p (receiverBoundaryMidpointEdge e) (receiverBoundaryMidpointCell e)
          (receiverBoundaryMidpointPoint e t))
  rw [receiverBoundaryMidpoint_owner,receiverBoundaryMidpoint_map]

theorem receiverRestriction_exterior_divided_midpoint
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (U : R.geometry.Gauge R.traceGeometry k) (hU : (R.response k hk).root U=0) (e : Fin 4) :
    p.epsilon⁻¹ • receiverExteriorTrace k alpha p (R.receiverRestriction k U) e=
      receiverBoundaryMidpointTrace k e
        ((R.sourceMidpointField hk U (receiverBoundaryMidpointEdge e)).cell
          (receiverBoundaryMidpointCell e)) := by
  rw [R.receiverRestriction_exterior_midpoint hsg U e]
  have hfield : (R.sourceMidpointField hk U (receiverBoundaryMidpointEdge e)).cell
      (receiverBoundaryMidpointCell e)=p.epsilon⁻¹ • R.sourceMidpointPolynomial U
        (receiverBoundaryMidpointEdge e) (receiverBoundaryMidpointCell e) := by
    change p.epsilon⁻¹ • (R.sourceMidpointPolynomial U
      (receiverBoundaryMidpointEdge e) (receiverBoundaryMidpointCell e)-
        horizontalPolynomialLinear k (R.retainedRootTrace hk U (receiverBoundaryMidpointEdge e)))=_
    rw [R.retainedRootTrace_zero_of_root_zero hk U hU,map_zero,sub_zero]
  rw [hfield,map_smul]

def receiverExteriorRemainderLinear (e : Fin 4) :
    R.geometry.Gauge R.traceGeometry k →ₗ[ℝ] totalDegreeSpace 1 k :=
  (lineEndpointRemainderLinear hk).comp
    (((LinearMap.proj e).comp (receiverExteriorTrace k alpha p)).comp (R.receiverRestriction k))

theorem receiverExteriorRemainderLinear_apply
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (U : R.geometry.Gauge R.traceGeometry k) (e : Fin 4) :
    R.receiverExteriorRemainderLinear hk e U=
      receiverExteriorTrace k alpha p (receiverCornerRemainder hk hsg (R.receiverRestriction k U)) e :=
  (receiverCornerRemainder_exterior hk hsg (R.receiverRestriction k U) e).symm

/-- No single cut owner is merged with its neighbor. Its entire fixed
short-side trace is charged to the complete sixteen-cell coefficient sum. -/
theorem receiverExteriorRemainder_zero_root_bound (hk : 0 < k) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (p : Parameters) (R : PhysicalModel alpha p)
      (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon),
      ∀ (U : R.geometry.Gauge R.traceGeometry k), (R.response k hk).root U=0 →
      ∀ e : Fin 4,
        coefficientSq (p.epsilon⁻¹ • R.receiverExteriorRemainderLinear hk e U) ≤
          C*(∑ a : Fin 4, ∑ j : Fin 4, ∑ b : Exponent 2 k,
            ((polynomialEvalEquiv 2 k).symm ((R.sourceMidpointField hk U a).cell j) b)^2) := by
  obtain ⟨C,hC,hbound⟩ := receiverBoundaryMidpoint_remainder_coefficient_bound hk
  refine ⟨C,hC,?_⟩
  intro p R hsg U hU e
  have htrace := R.receiverRestriction_exterior_divided_midpoint hk hsg U hU e
  change coefficientSq (p.epsilon⁻¹ •
    lineEndpointRemainderLinear hk (receiverExteriorTrace k alpha p (R.receiverRestriction k U) e)) ≤ _
  rw [← map_smul,htrace]
  have h := hbound e ((R.sourceMidpointField hk U (receiverBoundaryMidpointEdge e)).cell
    (receiverBoundaryMidpointCell e))
  have hcell : (∑ b : Exponent 2 k,
      ((polynomialEvalEquiv 2 k).symm ((R.sourceMidpointField hk U
        (receiverBoundaryMidpointEdge e)).cell (receiverBoundaryMidpointCell e)) b)^2) ≤
      ∑ j : Fin 4, ∑ b : Exponent 2 k,
        ((polynomialEvalEquiv 2 k).symm ((R.sourceMidpointField hk U
          (receiverBoundaryMidpointEdge e)).cell j) b)^2 :=
    Finset.single_le_sum (fun j _ => Finset.sum_nonneg (fun b _ =>
      sq_nonneg ((polynomialEvalEquiv 2 k).symm ((R.sourceMidpointField hk U
        (receiverBoundaryMidpointEdge e)).cell j) b))) (Finset.mem_univ (receiverBoundaryMidpointCell e))
  have hedge : (∑ j : Fin 4, ∑ b : Exponent 2 k,
      ((polynomialEvalEquiv 2 k).symm ((R.sourceMidpointField hk U
        (receiverBoundaryMidpointEdge e)).cell j) b)^2) ≤
      ∑ a : Fin 4, ∑ j : Fin 4, ∑ b : Exponent 2 k,
        ((polynomialEvalEquiv 2 k).symm ((R.sourceMidpointField hk U a).cell j) b)^2 :=
    Finset.single_le_sum (fun a _ => Finset.sum_nonneg (fun j _ =>
      Finset.sum_nonneg (fun b _ =>
        sq_nonneg ((polynomialEvalEquiv 2 k).symm ((R.sourceMidpointField hk U a).cell j) b))))
      (Finset.mem_univ (receiverBoundaryMidpointEdge e))
  exact h.trans (mul_le_mul_of_nonneg_left (hcell.trans hedge) (le_trans zero_le_one hC))

end PhysicalModel

/-- Actual minimizing endpoint-zero exterior data divided by epsilon.
The constant precedes every later width, model, cap and complete state. -/
theorem normalizedMinimizer_receiver_boundary_ordered (hk : 0 < k)
    (strip : FullStripLift k) (q : Parameters) (hq : Positive alpha q)
    (hqsg : FullSigns alpha q.u q.eta q.zeta q.epsilon) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1/6 ∧ delta ≤ q.epsilon ∧
      ∀ (p : Parameters) (R : PhysicalModel alpha p)
        (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon),
        p.u=q.u → p.eta=q.eta → p.zeta=q.zeta → p.epsilon < delta →
        ∀ (he : p.epsilon ≤ 1/4) (x : PlanarState k alpha) (e : Fin 4),
          coefficientSq (p.epsilon⁻¹ • receiverExteriorTrace k alpha p
            (receiverCornerRemainder hk hsg (R.receiverRestriction k (R.normalizedMinimizer hk x))) e) ≤
              p.epsilon*C*R.normalizedCurrentControlSize hk x := by
  obtain ⟨A,hA,delta,hd,hd6,hdq,htrack⟩ :=
    normalizedCurrentControlDeviation_coefficients_ordered hk strip q hq hqsg
  obtain ⟨B,hB,htrial⟩ := normalizedVelocityTrial_receiver_remainder_uniform hk strip alpha q.u q.eta
  obtain ⟨D,hD,hdifference⟩ := PhysicalModel.receiverExteriorRemainder_zero_root_bound
    (alpha := alpha) hk
  have hB0 : 0 ≤ B := le_trans zero_le_one hB
  have hD0 : 0 ≤ D := le_trans zero_le_one hD
  have hA0 : 0 ≤ A := le_trans zero_le_one hA
  refine ⟨2*(B+D*A),by linarith only [hB,mul_nonneg hD0 hA0],delta,hd,hd6,hdq,?_⟩
  intro p R hsg hu heta hzeta heps he x e
  let U := R.normalizedMinimizer hk x
  let T := R.normalizedCurrentControlTrial hk strip he hsg x
  let W := R.normalizedCurrentControlDeviation hk strip he hsg x
  let L := R.receiverExteriorRemainderLinear hk e
  let v := R.normalizedCentralVelocity hk x U
  let c := R.normalizedRawCommonVelocity hk U
  let I := velocityInputSq (x,v,c)
  let Q := R.normalizedCurrentControlSize hk x
  have hI0 : 0 ≤ I := velocityInputSq_nonnegative _
  have hQ0 : 0 ≤ Q := R.normalizedCurrentControlSize_nonnegative hk x
  have hIQ : I ≤ Q := le_add_of_nonneg_right (R.normalizedMinimizerEnergy_nonnegative hk x)
  have hep1 : p.epsilon ≤ 1 := (heps.le.trans hd6).trans (by norm_num)
  have hep2 : p.epsilon^2 ≤ p.epsilon := by
    rw [sq]
    exact mul_le_of_le_one_right R.positive.epsilon_pos.le hep1
  have hT : coefficientSq (p.epsilon⁻¹ • L T) ≤ B*p.epsilon^2*I := by
    dsimp only [L]
    rw [R.receiverExteriorRemainderLinear_apply hk hsg]
    exact htrial p hu heta R he hsg x v c e
  have hT' : coefficientSq (p.epsilon⁻¹ • L T) ≤ p.epsilon*B*Q := by
    calc
      _ ≤ B*p.epsilon^2*I := hT
      _ ≤ B*p.epsilon*I :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hep2 hB0) hI0
      _ ≤ B*p.epsilon*Q := mul_le_mul_of_nonneg_left hIQ
        (mul_nonneg hB0 R.positive.epsilon_pos.le)
      _ = _ := by ring
  have hW := hdifference p R hsg W
    (R.normalizedCurrentControlDeviation_root hk strip he hsg x) e
  have hcoeff := htrack p R hsg hu heta hzeta heps he x
  have hW' : coefficientSq (p.epsilon⁻¹ • L W) ≤ D*(p.epsilon*A*Q) :=
    hW.trans (mul_le_mul_of_nonneg_left hcoeff hD0)
  have hUW : U=T-W := by dsimp [T,W,PhysicalModel.normalizedCurrentControlDeviation,U]; abel
  rw [← R.receiverExteriorRemainderLinear_apply hk hsg]
  change coefficientSq (p.epsilon⁻¹ • L U) ≤ _
  rw [hUW,map_sub L T W,smul_sub,sub_eq_add_neg]
  have hadd := coefficientSq_add_le (p.epsilon⁻¹ • L T) (-(p.epsilon⁻¹ • L W))
  rw [coefficientSq_neg] at hadd
  change coefficientSq ((p.epsilon⁻¹ • L T)+ -(p.epsilon⁻¹ • L W)) ≤
    p.epsilon*(2*(B+D*A))*Q
  linarith only [hadd,hT',hW']

/-- A summed boundary norm suitable for the full receiver condensation. -/
theorem normalizedMinimizer_receiver_boundary_sum_ordered (hk : 0 < k)
    (strip : FullStripLift k) (q : Parameters) (hq : Positive alpha q)
    (hqsg : FullSigns alpha q.u q.eta q.zeta q.epsilon) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1/6 ∧ delta ≤ q.epsilon ∧
      ∀ (p : Parameters) (R : PhysicalModel alpha p)
        (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon),
        p.u=q.u → p.eta=q.eta → p.zeta=q.zeta → p.epsilon < delta →
        ∀ (he : p.epsilon ≤ 1/4) (x : PlanarState k alpha),
          (∑ e : Fin 4, coefficientSq (p.epsilon⁻¹ • receiverExteriorTrace k alpha p
            (receiverCornerRemainder hk hsg (R.receiverRestriction k (R.normalizedMinimizer hk x))) e)) ≤
              p.epsilon*C*R.normalizedCurrentControlSize hk x := by
  obtain ⟨C,hC,delta,hd,hd6,hdq,hbound⟩ :=
    normalizedMinimizer_receiver_boundary_ordered hk strip q hq hqsg
  refine ⟨4*C,by linarith,delta,hd,hd6,hdq,?_⟩
  intro p R hsg hu heta hzeta heps he x
  have h := Finset.sum_le_sum (s := Finset.univ) (fun e _ =>
    hbound p R hsg hu heta hzeta heps he x e)
  calc
    _ ≤ ∑ e : Fin 4, p.epsilon*C*R.normalizedCurrentControlSize hk x := h
    _ = p.epsilon*(4*C)*R.normalizedCurrentControlSize hk x := by
      simp only [Fin.sum_univ_succ,Finset.sum_empty,add_zero]
      ring

end RitzPk.Completion.Planar
