import RitzPk.Completion.Planar.PhysicalCapEdges
import RitzPk.Completion.Planar.PhysicalScale
import RitzPk.Completion.Planar.FiniteTrialBounds

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set
open scoped BigOperators Classical

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

theorem trial_lineDerivative_add (q r : totalDegreeSpace 1 k) :
    lineDerivative (q + r) = lineDerivative q + lineDerivative r :=
  (lineDerivativeLinear k).map_add q r

theorem trial_lineDerivative_smul (a : ℝ) (q : totalDegreeSpace 1 k) :
    lineDerivative (a • q) = a • lineDerivative q :=
  (lineDerivativeLinear k).map_smul a q

theorem trial_lineEuler_add (hk : 0 < k) (q r : totalDegreeSpace 1 k) :
    lineEuler hk (q + r) = lineEuler hk q + lineEuler hk r :=
  (lineEulerLinear hk).map_add q r

theorem trial_lineEuler_as_function (hk : 0 < k) (q : totalDegreeSpace 1 k) :
    lineEulerLinear hk q = lineEuler hk q := rfl

theorem trial_lineDerivative_as_function (q : totalDegreeSpace 1 k) :
    lineDerivativeLinear k q = lineDerivative q := rfl

theorem trial_lineDerivative_constant (a : ℝ) : lineDerivative (lineConstant k a) = 0 :=
  Subtype.ext (directional_const (linePoint 1) a)

theorem trial_lineEuler_constant (hk : 0 < k) (a : ℝ) :
    lineEuler hk (lineConstant k a) = 0 := by
  apply Subtype.ext
  funext x
  change x 0*directional (linePoint 1) (fun _ => a) x = 0
  rw [directional_const,Pi.zero_apply,mul_zero]

def trialShortAffine (hk : 0 < k) (x : PlanarState k alpha) : totalDegreeSpace 1 k :=
  lineEndpointAffine hk (lineValue x.1.val 1) (lineValue x.1.val 0-lineValue x.2.1.val 0)

theorem physicalTrial_scaled_edge_traces (hk : 0 < k) (u : ℝ)
    (x : PlanarState k alpha) :
    physicalTrialEdgeTrace hk (shortScaleInv u x) 0 = x.1.val ∧
    physicalTrialEdgeTrace hk (shortScaleInv u x) 1 = x.2.2.1.val+lineConstant k (lineValue x.1.val 0) ∧
    physicalTrialEdgeTrace hk (shortScaleInv u x) 2 =
      x.2.2.1.val+lineConstant k (lineValue x.1.val 0)-x.2.1.val ∧
    physicalTrialEdgeTrace hk (shortScaleInv u x) 3 =
      trialShortAffine hk x+(Real.sqrt u)⁻¹ • x.2.2.2.val := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem physicalTrial_scaling_commutes (hk : 0 < k) (u eta : ℝ)
    (x : PlanarState k alpha) :
    physicalTrialGenerator hk alpha eta (shortScaleInv u x) =
      shortScaleInv u (physicalTrialGenerator hk alpha eta x) := by
  refine Prod.ext rfl ?_
  refine Prod.ext rfl ?_
  refine Prod.ext rfl ?_
  exact (smul_neg (Real.sqrt u)⁻¹ x.2.2.2).symm

theorem physicalTrialF_value_restored (hk : 0 < k) (eta : ℝ)
    (F : totalDegreeSpace 1 k) (t : ℝ) :
    lineValue (physicalTrialFLinear hk alpha eta F) t+
      physicalTrialCommonVelocity alpha eta F =
      -(t-physicalTrialCenter alpha eta)*lineValue (lineDerivative F) t := by
  change (-(t*lineValue (lineDerivative F) t-
      physicalTrialCenter alpha eta*lineValue (lineDerivative F) t)-
    (physicalTrialCenter alpha eta-alpha)*lineValue (lineDerivative F) alpha)+
    (physicalTrialCenter alpha eta-alpha)*lineValue (lineDerivative F) alpha = _
  ring

theorem physicalTrial_raw_velocity_longU (hk : 0 < k) (u eta : ℝ)
    (x : PlanarState k alpha) :
    physicalTrialRawEdgeVelocity hk eta (shortScaleInv u x) 1 =
      -x.2.2.1.val+lineConstant k
        (physicalTrialCenter alpha eta*lineValue (lineDerivative x.1.val) 0) := by
  apply lineValue_injective
  funext t
  change -lineValue x.2.2.1.val t+lineValue (physicalTrialFLinear hk alpha eta x.1.val) 0+
    physicalTrialCommonVelocity alpha eta x.1.val =
    -lineValue x.2.2.1.val t+physicalTrialCenter alpha eta*lineValue (lineDerivative x.1.val) 0
  linarith [physicalTrialF_value_restored (alpha := alpha) hk eta x.1.val 0]

theorem physicalTrial_raw_velocity_longV (hk : 0 < k) (u eta : ℝ)
    (x : PlanarState k alpha) :
    physicalTrialRawEdgeVelocity hk eta (shortScaleInv u x) 2 =
      -(x.2.2.1.val-x.2.1.val)+lineConstant k
        (physicalTrialCenter alpha eta*lineValue (lineDerivative x.1.val) 0) := by
  apply lineValue_injective
  funext t
  change (-lineValue x.2.2.1.val t+lineValue (physicalTrialFLinear hk alpha eta x.1.val) 0)-
    (-lineValue x.2.1.val t)+physicalTrialCommonVelocity alpha eta x.1.val =
    -(lineValue x.2.2.1.val t-lineValue x.2.1.val t)+
      physicalTrialCenter alpha eta*lineValue (lineDerivative x.1.val) 0
  linarith [physicalTrialF_value_restored (alpha := alpha) hk eta x.1.val 0]

def trialLongMismatch (hk : 0 < k) (xi a : ℝ)
    (F c : totalDegreeSpace 1 k) : totalDegreeSpace 1 k :=
  -c+lineEuler hk c-a • lineDerivative c+
    lineConstant k (xi*lineValue (lineDerivative F) 0)

theorem physicalTrial_longU_mismatch (hk : 0 < k) (x : PlanarState k alpha) :
    physicalTrialEdgeMismatch hk p (shortScaleInv p.u x) 1 =
      trialLongMismatch hk (physicalTrialCenter alpha p.eta)
        (physicalEdgeCenter alpha p.u p.eta 1) x.1.val x.2.2.1.val := by
  unfold physicalTrialEdgeMismatch
  rw [physicalTrial_raw_velocity_longU,(physicalTrial_scaled_edge_traces hk p.u x).2.1]
  rw [trial_lineEuler_add hk,trial_lineDerivative_add,
    trial_lineEuler_constant,trial_lineDerivative_constant,add_zero,add_zero]
  unfold trialLongMismatch
  abel

theorem physicalTrial_longV_mismatch (hk : 0 < k) (x : PlanarState k alpha) :
    physicalTrialEdgeMismatch hk p (shortScaleInv p.u x) 2 =
      trialLongMismatch hk (physicalTrialCenter alpha p.eta)
        (physicalEdgeCenter alpha p.u p.eta 2) x.1.val (x.2.2.1.val-x.2.1.val) := by
  unfold physicalTrialEdgeMismatch
  rw [physicalTrial_raw_velocity_longV,(physicalTrial_scaled_edge_traces hk p.u x).2.2.1]
  have he : x.2.2.1.val+lineConstant k (lineValue x.1.val 0)-x.2.1.val =
      (x.2.2.1.val-x.2.1.val)+lineConstant k (lineValue x.1.val 0) := by abel
  rw [he,trial_lineEuler_add hk,trial_lineDerivative_add,
    trial_lineEuler_constant,trial_lineDerivative_constant,add_zero,add_zero]
  unfold trialLongMismatch
  abel

def trialShortRegularMismatch (hk : 0 < k) (eta a : ℝ)
    (x : PlanarState k alpha) : totalDegreeSpace 1 k :=
  trialShortAffine hk (physicalTrialGenerator hk alpha eta x)+
    lineConstant k (physicalTrialCommonVelocity alpha eta x.1.val)+
    lineEuler hk (trialShortAffine hk x)-a • lineDerivative (trialShortAffine hk x)

def trialShortBubbleMismatch (hk : 0 < k) (a : ℝ)
    (x : PlanarState k alpha) : totalDegreeSpace 1 k :=
  -x.2.2.2.val+lineEuler hk x.2.2.2.val-a • lineDerivative x.2.2.2.val

/-- This exact identity is where the entire u^(-1/2) short mode is
compensated. It includes H's interior and top coefficients. -/
theorem physicalTrial_short_derivative_scaled (hk : 0 < k) (u : ℝ) (hu : 0 < u)
    (x : PlanarState k alpha) :
    Real.sqrt u • lineDerivative (physicalTrialEdgeTrace hk (shortScaleInv u x) 3) =
      Real.sqrt u • lineDerivative (trialShortAffine hk x)+lineDerivative x.2.2.2.val := by
  rw [(physicalTrial_scaled_edge_traces hk u x).2.2.2,
    trial_lineDerivative_add,trial_lineDerivative_smul,smul_add,
    smul_smul,mul_inv_cancel₀ (Real.sqrt_pos.mpr hu).ne',one_smul]

theorem physicalTrial_short_mismatch_split (hk : 0 < k) (x : PlanarState k alpha) :
    physicalTrialEdgeMismatch hk p (shortScaleInv p.u x) 3 =
      trialShortRegularMismatch hk p.eta (physicalEdgeCenter alpha p.u p.eta 3) x+
      (Real.sqrt p.u)⁻¹ • trialShortBubbleMismatch hk (physicalEdgeCenter alpha p.u p.eta 3) x := by
  unfold physicalTrialEdgeMismatch physicalTrialRawEdgeVelocity
  rw [physicalTrial_scaling_commutes,
    (physicalTrial_scaled_edge_traces hk p.u (physicalTrialGenerator hk alpha p.eta x)).2.2.2,
    (physicalTrial_scaled_edge_traces hk p.u x).2.2.2]
  change (trialShortAffine hk (physicalTrialGenerator hk alpha p.eta x)+
      (Real.sqrt p.u)⁻¹ • (-x.2.2.2.val))+
    lineConstant k (physicalTrialCommonVelocity alpha p.eta x.1.val)+
    lineEulerLinear hk (trialShortAffine hk x+(Real.sqrt p.u)⁻¹ • x.2.2.2.val)-
    physicalEdgeCenter alpha p.u p.eta 3 •
      lineDerivativeLinear k (trialShortAffine hk x+(Real.sqrt p.u)⁻¹ • x.2.2.2.val) = _
  simp only [map_add,map_smul,trialShortRegularMismatch,trialShortBubbleMismatch,
    smul_add,smul_sub,smul_neg,smul_smul]
  rw [mul_comm (physicalEdgeCenter alpha p.u p.eta 3) ((Real.sqrt p.u)⁻¹)]
  simp only [trial_lineEuler_as_function, trial_lineDerivative_as_function]
  abel

theorem physicalTrial_short_mismatch_scaled (hk : 0 < k) (hp : Positive alpha p)
    (x : PlanarState k alpha) :
    Real.sqrt p.u • physicalTrialEdgeMismatch hk p (shortScaleInv p.u x) 3 =
      Real.sqrt p.u • trialShortRegularMismatch hk p.eta (physicalEdgeCenter alpha p.u p.eta 3) x+
      trialShortBubbleMismatch hk (physicalEdgeCenter alpha p.u p.eta 3) x := by
  rw [physicalTrial_short_mismatch_split,smul_add,smul_smul,
    mul_inv_cancel₀ (Real.sqrt_pos.mpr hp.u_pos).ne',one_smul]

theorem trial_lineL2Pair_sqrt_scaling (u : ℝ) (hu : 0 ≤ u) (q : totalDegreeSpace 1 k) :
    lineL2Pair (Real.sqrt u • q) (Real.sqrt u • q) = u*lineL2Pair q q := by
  change lineL2Action k (Real.sqrt u • q) (Real.sqrt u • q) = u*lineL2Action k q q
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
  rw [← mul_assoc,← pow_two,Real.sq_sqrt hu]

theorem trial_stripPair_sqrt_scaling (u : ℝ) (hu : 0 ≤ u) (q : totalDegreeSpace 1 k) :
    stripPair k (Real.sqrt u • q) (Real.sqrt u • q) = u*stripPair k q q := by
  simp only [← stripAction_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
  rw [← mul_assoc,← pow_two,Real.sq_sqrt hu]

def normalizedPhysicalTrialLeadingCost (hk : 0 < k) (p : Parameters)
    (x : PlanarState k alpha) : ℝ :=
  p.u*physicalTrialLeadingCollarCost hk p (shortScaleInv p.u x)

/-- Exact normalized sum before an estimate. The characteristic normal
penalty is zero; both short quadratic terms have lost their singular
coordinate factor through an equality, not through a norm convention. -/
theorem normalizedPhysicalTrialLeadingCost_formula (hk : 0 < k) (hp : Positive alpha p)
    (x : PlanarState k alpha) :
    normalizedPhysicalTrialLeadingCost hk p x =
      (p.u*physicalEdgeHeight alpha p.u p.eta 0)*lineL2Pair (lineDerivative x.1.val) (lineDerivative x.1.val)+
      (p.u*physicalEdgeHeight alpha p.u p.eta 1)*lineL2Pair (lineDerivative x.2.2.1.val) (lineDerivative x.2.2.1.val)+
      (p.u/physicalEdgeHeight alpha p.u p.eta 1)*stripPair k
        (trialLongMismatch hk (physicalTrialCenter alpha p.eta) (physicalEdgeCenter alpha p.u p.eta 1) x.1.val x.2.2.1.val)
        (trialLongMismatch hk (physicalTrialCenter alpha p.eta) (physicalEdgeCenter alpha p.u p.eta 1) x.1.val x.2.2.1.val)+
      (p.u*physicalEdgeHeight alpha p.u p.eta 2)*lineL2Pair
        (lineDerivative (x.2.2.1.val-x.2.1.val)) (lineDerivative (x.2.2.1.val-x.2.1.val))+
      (p.u/physicalEdgeHeight alpha p.u p.eta 2)*stripPair k
        (trialLongMismatch hk (physicalTrialCenter alpha p.eta) (physicalEdgeCenter alpha p.u p.eta 2) x.1.val (x.2.2.1.val-x.2.1.val))
        (trialLongMismatch hk (physicalTrialCenter alpha p.eta) (physicalEdgeCenter alpha p.u p.eta 2) x.1.val (x.2.2.1.val-x.2.1.val))+
      physicalEdgeHeight alpha p.u p.eta 3*lineL2Pair
        (Real.sqrt p.u • lineDerivative (trialShortAffine hk x)+lineDerivative x.2.2.2.val)
        (Real.sqrt p.u • lineDerivative (trialShortAffine hk x)+lineDerivative x.2.2.2.val)+
      (physicalEdgeHeight alpha p.u p.eta 3)⁻¹*stripPair k
        (Real.sqrt p.u • trialShortRegularMismatch hk p.eta (physicalEdgeCenter alpha p.u p.eta 3) x+
          trialShortBubbleMismatch hk (physicalEdgeCenter alpha p.u p.eta 3) x)
        (Real.sqrt p.u • trialShortRegularMismatch hk p.eta (physicalEdgeCenter alpha p.u p.eta 3) x+
          trialShortBubbleMismatch hk (physicalEdgeCenter alpha p.u p.eta 3) x) := by
  have hdu : lineDerivative (physicalTrialEdgeTrace hk (shortScaleInv p.u x) 1) =
      lineDerivative x.2.2.1.val := by
    rw [(physicalTrial_scaled_edge_traces hk p.u x).2.1,trial_lineDerivative_add,
      trial_lineDerivative_constant,add_zero]
  have hdv : lineDerivative (physicalTrialEdgeTrace hk (shortScaleInv p.u x) 2) =
      lineDerivative (x.2.2.1.val-x.2.1.val) := by
    rw [(physicalTrial_scaled_edge_traces hk p.u x).2.2.1]
    have he : x.2.2.1.val+lineConstant k (lineValue x.1.val 0)-x.2.1.val =
        (x.2.2.1.val-x.2.1.val)+lineConstant k (lineValue x.1.val 0) := by abel
    rw [he,trial_lineDerivative_add,trial_lineDerivative_constant,add_zero]
  have hshortL := trial_lineL2Pair_sqrt_scaling p.u hp.u_pos.le
    (lineDerivative (physicalTrialEdgeTrace hk (shortScaleInv p.u x) 3))
  rw [physicalTrial_short_derivative_scaled hk p.u hp.u_pos] at hshortL
  have hshortN := trial_stripPair_sqrt_scaling p.u hp.u_pos.le
    (physicalTrialEdgeMismatch hk p (shortScaleInv p.u x) 3)
  rw [physicalTrial_short_mismatch_scaled hk hp] at hshortN
  have hsum (f : Fin 4 → ℝ) : (∑ e, f e) = f 0+f 1+f 2+f 3 := by
    simp [Fin.sum_univ_succ,add_assoc]
  unfold normalizedPhysicalTrialLeadingCost physicalTrialLeadingCollarCost
  rw [hsum]
  simp only [
    physicalTrial_characteristic_mismatch_zero hk hp,
    (physicalTrial_scaled_edge_traces hk p.u x).1,hdu,hdv,
    physicalTrial_longU_mismatch,physicalTrial_longV_mismatch]
  have hz : stripPair k (0 : totalDegreeSpace 1 k) 0 = 0 := by
    simp only [← stripAction_apply,map_zero,LinearMap.zero_apply]
  rw [hz,hshortL,hshortN]
  simp only [div_eq_mul_inv]
  ring

end RitzPk.Completion.Planar
