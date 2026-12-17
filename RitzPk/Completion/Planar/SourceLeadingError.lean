import RitzPk.Completion.Planar.SourceLeadingPairing
import RitzPk.Completion.Planar.FiniteTrialCost

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set
open scoped BigOperators Classical Topology

variable {k : ℕ} {alpha : ℝ}

def sourceShortRegularLinear (hk : 0<k) (a : ℝ) :
    VelocityTrialInput k alpha →ₗ[ℝ] totalDegreeSpace 1 k :=
  (trialShortAffineLinear hk alpha).comp velocityInputVelocity+
    (lineConstantLinear k).comp velocityInputCommon+
    (lineEulerLinear hk).comp ((trialShortAffineLinear hk alpha).comp velocityInputRoot)-
    a • (lineDerivativeLinear k).comp
      ((trialShortAffineLinear hk alpha).comp velocityInputRoot)

@[simp] theorem sourceShortRegularLinear_apply (hk : 0<k) (a : ℝ)
    (w : VelocityTrialInput k alpha) :
    sourceShortRegularLinear hk a w=
      velocityShortRegularMismatch hk a w.1 w.2.1 w.2.2 := rfl

def sourceShortBubbleLinear (hk : 0<k) (a : ℝ) :
    VelocityTrialInput k alpha →ₗ[ℝ] totalDegreeSpace 1 k :=
  (stateBlockLinear k alpha 3).comp velocityInputVelocity+
    (lineEulerLinear hk).comp ((stateBlockLinear k alpha 3).comp velocityInputRoot)-
    a • (lineDerivativeLinear k).comp
      ((stateBlockLinear k alpha 3).comp velocityInputRoot)

@[simp] theorem sourceShortBubbleLinear_apply (hk : 0<k) (a : ℝ)
    (w : VelocityTrialInput k alpha) :
    sourceShortBubbleLinear hk a w=
      velocityShortBubbleMismatch hk a w.1 w.2.1 := rfl

/-- Actual scaled residual, with no division by the short scale. The
only denominator is 1-eta, bounded away from zero on the fixed rectangle. -/
def sourceLeadingErrorLinear (hk : 0<k) (s eta : ℝ) :
    Module.Dual ℝ (VelocityTrialInput k alpha) :=
  -(1-alpha) •
    (s • (lineEval k 0).comp ((lineDerivativeLinear k).comp
      ((trialShortAffineLinear hk alpha).comp velocityInputRoot))+
      (lineEval k 0).comp ((lineDerivativeLinear k).comp
        ((stateBlockLinear k alpha 3).comp velocityInputRoot)))-
    (1-eta)⁻¹ • ((stripAction k).flip
      (lineEndpointAffine hk (endpointDimension k) 0)).comp
        (s • sourceShortRegularLinear hk ((1-alpha)*eta)+
          sourceShortBubbleLinear hk ((1-alpha)*eta))

theorem sourceLeadingErrorLinear_apply (hk : 0<k) (s eta : ℝ)
    (w : VelocityTrialInput k alpha) :
    sourceLeadingErrorLinear hk s eta w=
      -(1-alpha)*(s*lineValue (lineDerivative (trialShortAffine hk w.1)) 0+
        lineValue (lineDerivative w.1.2.2.2.val) 0)-
      (1-eta)⁻¹*stripPair k
        (s • velocityShortRegularMismatch hk ((1-alpha)*eta) w.1 w.2.1 w.2.2+
          velocityShortBubbleMismatch hk ((1-alpha)*eta) w.1 w.2.1)
        (lineEndpointAffine hk (endpointDimension k) 0) := by
  change -(1-alpha)*(s*lineValue (lineDerivative (trialShortAffine hk w.1)) 0+
      lineValue (lineDerivative w.1.2.2.2.val) 0)-
    (1-eta)⁻¹*stripAction k _ (lineEndpointAffine hk (endpointDimension k) 0)=_
  rw [stripAction_apply]
  rfl

/-- The original physical error is exactly sqrt(u) times the full
regular residual. No H mode is discarded and no velocity is prescribed. -/
theorem sourceLeadingMainCut_sub_pairing_scaled (hk : 0<k) (p : Parameters)
    (hp : Positive alpha p) (C : EndpointCalibration k) (w : VelocityTrialInput k alpha) :
    sourceLeadingMainCut hk p w-
      (1-alpha)*normalizedVelocityLeadingAction hk p w (sourceLeadingInput C alpha)=
      Real.sqrt p.u*sourceLeadingErrorLinear hk (Real.sqrt p.u) p.eta w := by
  have hcenter : physicalEdgeCenter alpha p.u p.eta 3=(1-alpha)*p.eta :=
    physicalEdgeCenter_formula hp 3
  have hd := congrArg (lineEval k 0)
    (physicalTrial_short_derivative_scaled hk p.u hp.u_pos w.1)
  change Real.sqrt p.u*lineValue
      (lineDerivative (physicalTrialEdgeTrace hk (shortScaleInv p.u w.1) 3)) 0=
    Real.sqrt p.u*lineValue (lineDerivative (trialShortAffine hk w.1)) 0+
      lineValue (lineDerivative w.1.2.2.2.val) 0 at hd
  have hm := congrArg ((stripAction k).flip
    (lineEndpointAffine hk (endpointDimension k) 0))
    (velocityPhysicalMismatch_short_scaled hk hp w.1 w.2.1 w.2.2)
  rw [hcenter] at hm
  rw [map_smul] at hm
  simp only [LinearMap.flip_apply,stripAction_apply,smul_eq_mul] at hm
  change Real.sqrt p.u*stripPair k (velocityPhysicalMismatchLinear hk p 3 w)
      (lineEndpointAffine hk (endpointDimension k) 0)=
    stripPair k
      (Real.sqrt p.u • velocityShortRegularMismatch hk ((1-alpha)*p.eta) w.1 w.2.1 w.2.2+
        velocityShortBubbleMismatch hk ((1-alpha)*p.eta) w.1 w.2.1)
      (lineEndpointAffine hk (endpointDimension k) 0) at hm
  have hscale (a b m s u t : ℝ) (hs : s^2=u) :
      -a*u*b-u/t*m=s*(-a*(s*b)-t⁻¹*(s*m)) := by
    rw [← hs]
    simp only [div_eq_mul_inv]
    ring
  rw [sourceLeadingMainCut_sub_pairing hk p hp C w,sourceLeadingErrorLinear_apply,
    ← hd,← hm]
  exact hscale _ _ _ _ _ _ (Real.sq_sqrt hp.u_pos.le)

/-- A fixed compact rectangle controls this genuine full-input linear
family. It is independent of all physical widths and of the calibration. -/
theorem sourceLeadingErrorLinear_compact_bound (hk : 0<k) (alpha : ℝ) :
    ∃ B : ℝ, 1≤B ∧ ∀ s ∈ Icc (0:ℝ) 1, ∀ eta ∈ Icc (0:ℝ) (1/2),
      ∀ w : VelocityTrialInput k alpha,
        |sourceLeadingErrorLinear hk s eta w|≤B*Real.sqrt (velocityInputSq w) := by
  let K : Set (ℝ×ℝ) := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) (1/2)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  let Z := K
  letI : CompactSpace Z := isCompact_iff_compactSpace.mp hK
  let L : VelocityTrialInput k alpha →ₗ[ℝ] (Z→ℝ) :=
    LinearMap.pi (fun z => sourceLeadingErrorLinear hk z.val.1 z.val.2)
  have hs : Continuous (fun z : Z => z.val.1) :=
    continuous_fst.comp continuous_subtype_val
  have heta : Continuous (fun z : Z => z.val.2) :=
    continuous_snd.comp continuous_subtype_val
  have hi : Continuous (fun z : Z => (1-z.val.2)⁻¹) :=
    (continuous_const.sub heta).inv₀ (fun z => by
      change 1-z.val.2≠0
      have ht : z.val.2≤1/2 := z.property.2.2
      linarith)
  have hL : ∀ w, Continuous (L w) := by
    intro w
    change Continuous (fun z : Z => sourceLeadingErrorLinear hk z.val.1 z.val.2 w)
    simp only [sourceLeadingErrorLinear,sourceShortRegularLinear,sourceShortBubbleLinear,
      LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.comp_apply,
      map_add,map_sub,map_smul,smul_eq_mul]
    fun_prop
  have hne : (univ : Set Z).Nonempty := by
    refine ⟨⟨(0,0),?_⟩,mem_univ _⟩
    norm_num [Z,K]
  obtain ⟨B,hB,hbound⟩ := positiveFunctionFamily_compact_bound
    (velocityInputAction k alpha) velocityInputAction_positive velocityInputAction_symmetric
    L hL univ isCompact_univ hne
  refine ⟨B,hB,?_⟩
  intro s hs eta heta w
  have hz : (s,eta)∈K := ⟨hs,heta⟩
  have h := hbound w ⟨(s,eta),hz⟩ (mem_univ _)
  change ‖sourceLeadingErrorLinear hk s eta w‖≤
    B*Real.sqrt (velocityInputAction k alpha w w) at h
  simpa only [Real.norm_eq_abs,velocityInputAction_diagonal] using h

/-- Uniform O(sqrt(u)) bound for the actual leading source calibration.
The complete input coefficient square contains root, velocity and the
raw common constant; the constant is fixed before every small parameter. -/
theorem sourceLeadingMainCut_pairing_uniform_error (hk : 0<k) (alpha : ℝ) :
    ∃ B : ℝ, 1≤B ∧ ∀ p : Parameters, ∀ hp : Positive alpha p,
      ∀ C : EndpointCalibration k, ∀ w : VelocityTrialInput k alpha,
        |sourceLeadingMainCut hk p w-
          (1-alpha)*normalizedVelocityLeadingAction hk p w (sourceLeadingInput C alpha)|≤
          B*Real.sqrt p.u*Real.sqrt (velocityInputSq w) := by
  obtain ⟨B,hB,hbound⟩ := sourceLeadingErrorLinear_compact_bound hk alpha
  refine ⟨B,hB,?_⟩
  intro p hp C w
  have hs : Real.sqrt p.u∈Icc (0:ℝ) 1 := by
    refine ⟨Real.sqrt_nonneg _,?_⟩
    have hs2 := Real.sq_sqrt hp.u_pos.le
    have hs0 := Real.sqrt_nonneg p.u
    nlinarith [hp.u_lt]
  have heta : p.eta∈Icc (0:ℝ) (1/2) := ⟨hp.eta_pos.le,by linarith [hp.eta_lt]⟩
  rw [sourceLeadingMainCut_sub_pairing_scaled hk p hp C w,
    abs_mul,abs_of_nonneg (Real.sqrt_nonneg p.u)]
  calc
    Real.sqrt p.u*|sourceLeadingErrorLinear hk (Real.sqrt p.u) p.eta w|≤
        Real.sqrt p.u*(B*Real.sqrt (velocityInputSq w)) :=
      mul_le_mul_of_nonneg_left (hbound _ hs _ heta w) (Real.sqrt_nonneg p.u)
    _=B*Real.sqrt p.u*Real.sqrt (velocityInputSq w) := by ring

end RitzPk.Completion.Planar
