import RitzPk.Completion.Planar.ReceiverBoundaryTracking
import RitzPk.Completion.Planar.ReceiverSatelliteSplit

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set
open RitzPk.PlanarGeometry
open scoped BigOperators Classical

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

/-- The original material-source contrast, before the final width is
divided out.  In particular its common constant is retained in the
input and cancels by the actual four weights. -/
def sourceCutCornerFunctional (u eta : ℝ) : Module.Dual ℝ (Fin 4 → ℝ) :=
  (-u/eta) • ((LinearMap.proj 3).comp (receiverCornerModes eta))

theorem sourceCutCornerFunctional_apply (u eta : ℝ) (w : Fin 4 → ℝ) :
    sourceCutCornerFunctional u eta w=
      (-u/eta)*(eta*w 2+(2-2*eta)*w 1+2*eta*w 3-(2+eta)*w 0)/(1+eta) := by
  change (-u/eta)*((eta*w 2+(2-2*eta)*w 1+2*eta*w 3-(2+eta)*w 0)/(1+eta))=_
  ring

def sourceCutCornerWeights (u eta : ℝ) : Fin 4 → ℝ :=
  ![(u/eta)*(2+eta)/(1+eta),(-u/eta)*(2-2*eta)/(1+eta),
    (-u/eta)*eta/(1+eta),(-u/eta)*(2*eta)/(1+eta)]

theorem sourceCutCornerFunctional_sum (u eta : ℝ) (w : Fin 4 → ℝ) :
    sourceCutCornerFunctional u eta w=∑ e : Fin 4, sourceCutCornerWeights u eta e*w e := by
  rw [sourceCutCornerFunctional_apply]
  rw [Fin.sum_univ_four]
  change _ = (u/eta)*(2+eta)/(1+eta)*w 0+(-u/eta)*(2-2*eta)/(1+eta)*w 1+
    (-u/eta)*eta/(1+eta)*w 2+(-u/eta)*(2*eta)/(1+eta)*w 3
  ring

theorem sourceCutCornerFunctional_uniform_bound (u eta : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (w : Fin 4 → ℝ) (M : ℝ), 0 ≤ M →
      (∀ e, |w e| ≤ M) → |sourceCutCornerFunctional u eta w| ≤ C*M := by
  let C : ℝ := 1+∑ e : Fin 4, |sourceCutCornerWeights u eta e|
  have hsum : 0 ≤ ∑ e : Fin 4, |sourceCutCornerWeights u eta e| :=
    Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨C,by dsimp [C]; linarith,?_⟩
  intro w M hM hbound
  rw [sourceCutCornerFunctional_sum]
  calc
    _ ≤ ∑ e : Fin 4, |sourceCutCornerWeights u eta e*w e| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ e : Fin 4, |sourceCutCornerWeights u eta e| *M := by
      apply Finset.sum_le_sum
      intro e he
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hbound e) (abs_nonneg _)
    _ = (∑ e : Fin 4, |sourceCutCornerWeights u eta e|)*M := (Finset.sum_mul _ _ _).symm
    _ ≤ C*M := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hM

abbrev SourceCutMidpointData (k : ℕ) := Fin 4 → Fin 4 → totalDegreeSpace 2 k

def sourceCutMidpointProjection (k : ℕ) (e j : Fin 4) :
    SourceCutMidpointData k →ₗ[ℝ] totalDegreeSpace 2 k where
  toFun W := W e j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def sourceCutMidpointAction (k : ℕ) : RealAction (SourceCutMidpointData k) :=
  ∑ e : Fin 4, ∑ j : Fin 4,
    pullAction (sourceBoundaryPlaneCoefficientAction k) (sourceCutMidpointProjection k e j)

theorem sourceCutMidpointAction_diagonal (W : SourceCutMidpointData k) :
    sourceCutMidpointAction k W W=
      ∑ e : Fin 4, ∑ j : Fin 4, ∑ a : Exponent 2 k,
        ((polynomialEvalEquiv 2 k).symm (W e j) a)^2 := by
  simp only [sourceCutMidpointAction,LinearMap.sum_apply,pullAction_apply,
    sourceBoundaryPlaneCoefficientAction_diagonal]
  rfl

theorem sourceCutMidpointAction_symmetric : actionSymmetric (sourceCutMidpointAction k) := by
  intro W Z
  simp only [sourceCutMidpointAction,LinearMap.sum_apply,pullAction_apply]
  apply Finset.sum_congr rfl
  intro e he
  apply Finset.sum_congr rfl
  intro j hj
  exact sourceBoundaryPlaneCoefficientAction_symmetric _ _

theorem sourceCutMidpointAction_positive : actionPositive (sourceCutMidpointAction k) := by
  intro W hW
  rw [sourceCutMidpointAction_diagonal]
  by_contra hpos
  have hsum : (∑ e : Fin 4, ∑ j : Fin 4, ∑ a : Exponent 2 k,
      ((polynomialEvalEquiv 2 k).symm (W e j) a)^2) ≤ 0 := le_of_not_gt hpos
  have hzero (e j : Fin 4) : W e j=0 := by
    by_contra hne
    have hp := sourceBoundaryPlaneCoefficientAction_positive (W e j) hne
    rw [sourceBoundaryPlaneCoefficientAction_diagonal] at hp
    have hj := Finset.single_le_sum
      (fun b (_ : b ∈ Finset.univ) => Finset.sum_nonneg (s := Finset.univ) (fun a _ =>
        sq_nonneg ((polynomialEvalEquiv 2 k).symm (W e b) a))) (Finset.mem_univ j)
    have he := Finset.single_le_sum
      (fun b (_ : b ∈ Finset.univ) => Finset.sum_nonneg (s := Finset.univ) (fun c _ =>
        Finset.sum_nonneg (s := Finset.univ) (fun a _ =>
          sq_nonneg ((polynomialEvalEquiv 2 k).symm (W b c) a)))) (Finset.mem_univ e)
    exact (not_lt_of_ge (hj.trans (he.trans hsum))) hp
  exact hW (funext (fun e => funext (hzero e)))

/-- All four evaluations use their own original source-midpoint owner. -/
def sourceCutMidpointCorners (k : ℕ) : SourceCutMidpointData k →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun W e := lineValue (receiverBoundaryMidpointTrace k e
    (W (receiverBoundaryMidpointEdge e) (receiverBoundaryMidpointCell e))) 0
  map_add' W Z := by
    funext e
    simp only [Pi.add_apply,map_add,lineValue_add]
  map_smul' c W := by
    funext e
    simp only [Pi.smul_apply,map_smul,lineValue_smul,smul_eq_mul,RingHom.id_apply]

def sourceCutMidpointFunctional (k : ℕ) (u eta : ℝ) : Module.Dual ℝ (SourceCutMidpointData k) :=
  (sourceCutCornerFunctional u eta).comp (sourceCutMidpointCorners k)

theorem sourceCutMidpointFunctional_bound (k : ℕ) (u eta : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ W : SourceCutMidpointData k,
      (sourceCutMidpointFunctional k u eta W)^2 ≤
        C*(∑ e : Fin 4, ∑ j : Fin 4, ∑ a : Exponent 2 k,
          ((polynomialEvalEquiv 2 k).symm (W e j) a)^2) := by
  letI := totalDegreeSpace_finiteDimensional 2 k
  obtain ⟨C,hC,hbound⟩ := action_domination_exists (sourceCutMidpointAction k)
    (pullAction scalarProductAction (sourceCutMidpointFunctional k u eta))
    sourceCutMidpointAction_symmetric sourceCutMidpointAction_positive
  refine ⟨C,hC,?_⟩
  intro W
  simpa only [pullAction_apply,scalarProductAction,sourceCutMidpointAction_diagonal,pow_two]
    using! hbound W

namespace PhysicalModel
variable (R : PhysicalModel alpha p)

/-- The actual source-cut functional on the full original gauge space. -/
def sourceCutField (k : ℕ) : Module.Dual ℝ (R.geometry.Gauge R.traceGeometry k) :=
  p.epsilon⁻¹ • ((sourceCutCornerFunctional p.u p.eta).comp
    (receiverCornerData.comp (R.receiverRestriction k)))

theorem sourceCutField_minimizer (hk : 0 < k) (x : PlanarState k alpha) :
    R.sourceCutField k (R.normalizedMinimizer hk x)=R.finiteReceiverCutRow hk x := by
  change p.epsilon⁻¹*((-p.u/p.eta)*
    (receiverCornerModes p.eta (receiverCornerData
      (R.receiverRestriction k (R.normalizedMinimizer hk x))) 3))=
    (-p.u/(p.epsilon*p.eta))*(receiverCornerModes p.eta (receiverCornerData
      (R.receiverRestriction k (R.normalizedMinimizer hk x))) 3)
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem sourceCutField_zero_root_midpoint (hk : 0 < k)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (U : R.geometry.Gauge R.traceGeometry k) (hU : (R.response k hk).root U=0) :
    R.sourceCutField k U=sourceCutMidpointFunctional k p.u p.eta
      (fun e j => (R.sourceMidpointField hk U e).cell j) := by
  have hc : p.epsilon⁻¹ • receiverCornerData (R.receiverRestriction k U)=
      sourceCutMidpointCorners k (fun e j => (R.sourceMidpointField hk U e).cell j) := by
    funext e
    change p.epsilon⁻¹*lineValue (receiverExteriorTrace k alpha p
      (R.receiverRestriction k U) e) 0=_
    rw [← lineValue_smul,R.receiverRestriction_exterior_divided_midpoint hk hsg U hU e]
    rfl
  change p.epsilon⁻¹*(sourceCutCornerFunctional p.u p.eta
    (receiverCornerData (R.receiverRestriction k U)))=_
  calc
    _ = sourceCutCornerFunctional p.u p.eta
        (p.epsilon⁻¹ • receiverCornerData (R.receiverRestriction k U)) := (map_smul _ _ _).symm
    _ = _ := congrArg (sourceCutCornerFunctional p.u p.eta) hc

end PhysicalModel

/-- Fixed preceding geometry, then all later widths, actual models,
stationary PSD loads and complete states.  The full same-control size
is explicit; no all-index boundedness is presumed here. -/
theorem sourceCut_currentControl_difference_ordered (hk : 0 < k)
    (strip : FullStripLift k) (q : Parameters) (hq : Positive alpha q)
    (hqsg : FullSigns alpha q.u q.eta q.zeta q.epsilon) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1/6 ∧ delta ≤ q.epsilon ∧
      ∀ (p : Parameters) (R : PhysicalModel alpha p)
        (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon),
        p.u=q.u → p.eta=q.eta → p.zeta=q.zeta → p.epsilon < delta →
        ∀ (he : p.epsilon ≤ 1/4) (x : PlanarState k alpha),
          (R.finiteReceiverCutRow hk x-
            R.sourceCutField k (R.normalizedCurrentControlTrial hk strip he hsg x))^2 ≤
              p.epsilon*C*R.normalizedCurrentControlSize hk x := by
  obtain ⟨A,hA,delta,hd,hd6,hdq,hcoeff⟩ :=
    normalizedCurrentControlDeviation_coefficients_ordered hk strip q hq hqsg
  obtain ⟨B,hB,hcut⟩ := sourceCutMidpointFunctional_bound k q.u q.eta
  have hA0 : 0 ≤ A := le_trans zero_le_one hA
  have hB0 : 0 ≤ B := le_trans zero_le_one hB
  refine ⟨B*A,by simpa only [one_mul] using mul_le_mul hB hA zero_le_one hB0,
    delta,hd,hd6,hdq,?_⟩
  intro p R hsg hu heta hzeta heps he x
  let D := R.normalizedCurrentControlDeviation hk strip he hsg x
  let W : SourceCutMidpointData k := fun e j => (R.sourceMidpointField hk D e).cell j
  have hmid := R.sourceCutField_zero_root_midpoint hk hsg D
    (R.normalizedCurrentControlDeviation_root hk strip he hsg x)
  rw [hu,heta] at hmid
  have hdiff : R.finiteReceiverCutRow hk x-
      R.sourceCutField k (R.normalizedCurrentControlTrial hk strip he hsg x)=
        -(sourceCutMidpointFunctional k q.u q.eta W) := by
    rw [← R.sourceCutField_minimizer hk x]
    have hsub := (R.sourceCutField k).map_sub
      (R.normalizedCurrentControlTrial hk strip he hsg x) (R.normalizedMinimizer hk x)
    change R.sourceCutField k D=_ at hsub
    change R.sourceCutField k D=sourceCutMidpointFunctional k q.u q.eta W at hmid
    rw [← hmid,hsub,neg_sub]
  rw [hdiff,neg_sq]
  calc
    _ ≤ B*(∑ e : Fin 4, ∑ j : Fin 4, ∑ a : Exponent 2 k,
        ((polynomialEvalEquiv 2 k).symm (W e j) a)^2) := hcut W
    _ ≤ B*(p.epsilon*A*R.normalizedCurrentControlSize hk x) :=
      mul_le_mul_of_nonneg_left (hcoeff p R hsg hu heta hzeta heps he x) hB0
    _ = _ := by ring

end RitzPk.Completion.Planar
