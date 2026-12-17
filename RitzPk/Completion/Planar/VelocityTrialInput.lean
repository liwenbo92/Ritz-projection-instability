import RitzPk.Completion.Planar.VelocityTrialCollars
import RitzPk.Completion.Core.FiniteFrameMoments

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set
open scoped BigOperators Classical

abbrev VelocityTrialInput (k : ℕ) (alpha : ℝ) :=
  PlanarState k alpha × PlanarState k alpha × ℝ

variable {k d : ℕ} {alpha : ℝ}

def velocityInputRoot : VelocityTrialInput k alpha →ₗ[ℝ] PlanarState k alpha :=
  LinearMap.fst ℝ _ _

def velocityInputVelocity : VelocityTrialInput k alpha →ₗ[ℝ] PlanarState k alpha :=
  (LinearMap.fst ℝ _ _).comp (LinearMap.snd ℝ _ _)

def velocityInputCommon : VelocityTrialInput k alpha →ₗ[ℝ] ℝ :=
  (LinearMap.snd ℝ _ _).comp (LinearMap.snd ℝ _ _)

def velocityInputSq (w : VelocityTrialInput k alpha) : ℝ :=
  stateSq w.1+stateSq w.2.1+w.2.2^2

theorem velocityInputSq_nonnegative (w : VelocityTrialInput k alpha) :
    0 ≤ velocityInputSq w :=
  add_nonneg (add_nonneg (stateSq_nonneg w.1) (stateSq_nonneg w.2.1)) (sq_nonneg _)

theorem velocityInputSq_root_le (w : VelocityTrialInput k alpha) :
    stateSq w.1 ≤ velocityInputSq w := by
  dsimp [velocityInputSq]
  nlinarith [stateSq_nonneg w.2.1,sq_nonneg w.2.2]

def velocityInputAction (k : ℕ) (alpha : ℝ) : RealAction (VelocityTrialInput k alpha) :=
  pullAction (X := VelocityTrialInput k alpha) (trialStateCoefficientAction k alpha) (velocityInputRoot (k := k) (alpha := alpha))+
    pullAction (X := VelocityTrialInput k alpha) (trialStateCoefficientAction k alpha) (velocityInputVelocity (k := k) (alpha := alpha))+
      pullAction (X := VelocityTrialInput k alpha) scalarProductAction (velocityInputCommon (k := k) (alpha := alpha))

@[simp] theorem velocityInputAction_diagonal (w : VelocityTrialInput k alpha) :
    velocityInputAction k alpha w w=velocityInputSq w := by
  change trialStateCoefficientAction k alpha w.1 w.1+
    trialStateCoefficientAction k alpha w.2.1 w.2.1+w.2.2*w.2.2=
    stateSq w.1+stateSq w.2.1+w.2.2^2
  rw [trialStateCoefficientAction_diagonal,trialStateCoefficientAction_diagonal,pow_two]

theorem velocityInputAction_symmetric :
    actionSymmetric (velocityInputAction k alpha) := by
  intro w z
  change trialStateCoefficientAction k alpha w.1 z.1+
      trialStateCoefficientAction k alpha w.2.1 z.2.1+w.2.2*z.2.2=
    trialStateCoefficientAction k alpha z.1 w.1+
      trialStateCoefficientAction k alpha z.2.1 w.2.1+z.2.2*w.2.2
  rw [trialStateCoefficientAction_symmetric w.1 z.1,
    trialStateCoefficientAction_symmetric w.2.1 z.2.1,mul_comm w.2.2 z.2.2]

theorem velocityInputAction_positive :
    actionPositive (velocityInputAction k alpha) := by
  intro w hw
  rw [velocityInputAction_diagonal]
  by_contra h
  have hsum : velocityInputSq w=0 :=
    le_antisymm (le_of_not_gt h) (velocityInputSq_nonnegative w)
  have hx : stateSq w.1=0 := by
    dsimp [velocityInputSq] at hsum
    nlinarith [stateSq_nonneg w.1,stateSq_nonneg w.2.1,sq_nonneg w.2.2]
  have hv : stateSq w.2.1=0 := by
    dsimp [velocityInputSq] at hsum
    nlinarith [stateSq_nonneg w.1,stateSq_nonneg w.2.1,sq_nonneg w.2.2]
  have hc : w.2.2=0 := by
    apply sq_eq_zero_iff.mp
    dsimp [velocityInputSq] at hsum
    nlinarith [stateSq_nonneg w.1,stateSq_nonneg w.2.1,sq_nonneg w.2.2]
  have hx0 : w.1=0 := by
    by_contra hx0
    have hpos := trialStateCoefficientAction_positive w.1 hx0
    rw [trialStateCoefficientAction_diagonal,hx] at hpos
    exact (lt_irrefl 0) hpos
  have hv0 : w.2.1=0 := by
    by_contra hv0
    have hpos := trialStateCoefficientAction_positive w.2.1 hv0
    rw [trialStateCoefficientAction_diagonal,hv] at hpos
    exact (lt_irrefl 0) hpos
  exact hw (Prod.ext hx0 (Prod.ext hv0 hc))

/-- The existing finite-dimensional positive-action compact estimate
applies to the entire independent input, not a selected feedback graph. -/
theorem velocityInputPolynomial_compact_bound
    (L : VelocityTrialInput k alpha →ₗ[ℝ] totalDegreeSpace d k)
    (K : Set (E d)) (hK : IsCompact K) (hKne : K.Nonempty) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ w : VelocityTrialInput k alpha, ∀ z ∈ K,
      |(L w).val z| ≤ C*Real.sqrt (velocityInputSq w) := by
  obtain ⟨C,hC,hbound⟩ := positiveFunctionFamily_compact_bound
    (X := VelocityTrialInput k alpha) (Z := E d) (Y := ℝ)
    (velocityInputAction k alpha) velocityInputAction_positive velocityInputAction_symmetric
    ((totalDegreeSpace d k).subtype.comp L)
    (fun w => (totalDegree_contDiff (L w).property).continuous) K hK hKne
  refine ⟨C,hC,?_⟩
  intro w z hz
  have h := hbound w z hz
  change ‖(L w).val z‖ ≤ C*Real.sqrt (velocityInputAction k alpha w w) at h
  simpa only [Real.norm_eq_abs,velocityInputAction_diagonal] using h

def velocityTrialDeviationLinear (hk : 0 < k) (strip : FullStripLift k)
    (alpha : ℝ) (p : Parameters) (e : Fin 4) :
    VelocityTrialInput k alpha →ₗ[ℝ] StripField k :=
  (materialStripDeviationLinear hk strip
    (collarGeometricCenter (literalCollarEdge p e) (literalCollarDisplacement alpha p e))).comp
    (((literalCollarTraceLinear hk alpha e).comp velocityInputRoot).prod
      ((literalCollarPolynomialLinear k e).comp
        (((physicalTrialEdgeTraceLinear hk alpha e).comp velocityInputVelocity)+
          (lineConstantLinear k).comp velocityInputCommon)))

@[simp] theorem velocityTrialDeviationLinear_apply (hk : 0 < k)
    (strip : FullStripLift k) (p : Parameters) (e : Fin 4)
    (x v : PlanarState k alpha) (c : ℝ) :
    velocityTrialDeviationLinear hk strip alpha p e (x,v,c)=
      materialStripDeviation hk strip
        (collarGeometricCenter (literalCollarEdge p e) (literalCollarDisplacement alpha p e))
        (literalCollarTrace hk x e) (velocityLiteralEdge hk v c e) := by
  change materialStripDeviationLinear hk strip _
    (literalCollarTrace hk x e,velocityLiteralEdge hk v c e)=_
  exact materialStripDeviationLinear_apply hk strip _ _ _

theorem velocityTrialDeviationLinear_parameter_independence (hk : 0 < k)
    (strip : FullStripLift k) (p q : Parameters) (hu : p.u=q.u) (heta : p.eta=q.eta)
    (e : Fin 4) :
    velocityTrialDeviationLinear hk strip alpha p e=
      velocityTrialDeviationLinear hk strip alpha q e := by
  rcases p with ⟨u,eta,zeta,epsilon⟩
  rcases q with ⟨v,theta,xi,delta⟩
  change u=v at hu
  change eta=theta at heta
  subst v
  subst theta
  rfl

/-- The constant follows u,eta but precedes both later widths and every
independent root, velocity and raw common constant. -/
theorem velocityTrialDeviation_uniform_bound (hk : 0 < k) (strip : FullStripLift k)
    (alpha u eta : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ p : Parameters, p.u=u → p.eta=eta →
      ∀ w : VelocityTrialInput k alpha, ∀ e : Fin 4, ∀ i : Fin 2, ∀ z ∈ stripCell i,
        |((velocityTrialDeviationLinear hk strip alpha p e w).val i).val z| ≤
          C*Real.sqrt (velocityInputSq w) := by
  let q : Parameters := ⟨u,eta,0,0⟩
  have hlocal (a : Fin 4 × Fin 2) : ∃ C : ℝ, 1 ≤ C ∧
      ∀ w : VelocityTrialInput k alpha, ∀ z ∈ stripCell a.2,
        |((velocityTrialDeviationLinear hk strip alpha q a.1 w).val a.2).val z| ≤
          C*Real.sqrt (velocityInputSq w) :=
    velocityInputPolynomial_compact_bound
      ((stripCellPolynomialLinear k a.2).comp (velocityTrialDeviationLinear hk strip alpha q a.1))
      (stripCell a.2) (stripCell_isCompact a.2)
      ⟨stripReferenceVertices a.2 0,stripReferenceVertices_mem a.2 0⟩
  choose C hC hbound using hlocal
  let B : ℝ := ∑ a : Fin 4 × Fin 2, C a
  have hle (a : Fin 4 × Fin 2) : C a ≤ B :=
    Finset.single_le_sum (fun b _ => (show (0:ℝ) ≤ 1 by norm_num).trans (hC b))
      (Finset.mem_univ a)
  refine ⟨B,(hC (0,0)).trans (hle (0,0)),?_⟩
  intro p hp heta w e i z hz
  rw [velocityTrialDeviationLinear_parameter_independence hk strip p q hp heta e]
  exact (hbound (e,i) w z hz).trans
    (mul_le_mul_of_nonneg_right (hle (e,i)) (Real.sqrt_nonneg _))

end RitzPk.Completion.Planar
