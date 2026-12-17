import RitzPk.Completion.Planar.FiniteTrialRemainder

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev
open scoped Classical

variable {k : ℕ} {alpha : ℝ}

theorem physicalTrial_central_quadratic_bound (hk : 0 < k)
    (V : RealAction (PlanarState k alpha)) (eta : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x : PlanarState k alpha,
      V (physicalTrialGenerator hk alpha eta x) (physicalTrialGenerator hk alpha eta x) ≤
        C*stateSq x := by
  obtain ⟨C,hC,hbound⟩ := action_domination_exists (X := PlanarState k alpha)
    (trialStateCoefficientAction k alpha)
    (pullAction V (physicalTrialGenerator hk alpha eta))
    trialStateCoefficientAction_symmetric trialStateCoefficientAction_positive
  exact ⟨C,hC,fun x => by
    simpa only [pullAction_apply,trialStateCoefficientAction_diagonal] using hbound x⟩

def physicalTrialCentralState (hk : 0 < k) (eta epsilon : ℝ)
    (x : PlanarState k alpha) : PlanarState k alpha :=
  x+epsilon • physicalTrialGenerator hk alpha eta x

/-- The state update has the full physical edge trace after restoring
one common child constant. This is an equality of whole polynomials. -/
theorem physicalTrialCentralState_raw_edge (hk : 0 < k) (eta epsilon : ℝ)
    (x : PlanarState k alpha) (e : Fin 4) :
    physicalTrialEdgeTrace hk (physicalTrialCentralState hk eta epsilon x) e+
      lineConstant k (epsilon*physicalTrialCommonVelocity alpha eta x.1.val)=
      physicalTrialEdgeTrace hk x e+epsilon • physicalTrialRawEdgeVelocity hk eta x e := by
  change physicalTrialEdgeTraceLinear hk alpha e
      (x+epsilon • physicalTrialGenerator hk alpha eta x)+
      lineConstant k (epsilon*physicalTrialCommonVelocity alpha eta x.1.val)=_
  rw [map_add,map_smul,lineConstant_mul]
  change physicalTrialEdgeTrace hk x e+
      epsilon • physicalTrialEdgeTrace hk (physicalTrialGenerator hk alpha eta x) e+
      epsilon • lineConstant k (physicalTrialCommonVelocity alpha eta x.1.val)=_
  unfold physicalTrialRawEdgeVelocity
  rw [smul_add,add_assoc]

theorem physicalTrialCentralState_shortScaleInv (hk : 0 < k) (u eta epsilon : ℝ)
    (x : PlanarState k alpha) :
    shortScaleInv u (physicalTrialCentralState hk eta epsilon x)=
      physicalTrialCentralState hk eta epsilon (shortScaleInv u x) := by
  unfold physicalTrialCentralState
  rw [map_add,map_smul,← physicalTrial_scaling_commutes]

/-- The central storage update is exactly the child trace already
realized on each complete collar edge, in the original short scaling.
Only the common additive physical constant is removed by the quotient. -/
theorem literalPhysicalCollarTrial_normalized_child (hk : 0 < k) (strip : FullStripLift k)
    {p : Parameters} (hp : Positive alpha p) (x : PlanarState k alpha) (e : Fin 4)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ((literalPhysicalCollarTrial hk strip hp (shortScaleInv p.u x) e).val 1).val
      (centralEdgePoint alpha p e t)=
      lineValue (physicalTrialEdgeTrace hk
        (shortScaleInv p.u (physicalTrialCentralState hk p.eta p.epsilon x)) e) t+
      p.epsilon*physicalTrialCommonVelocity alpha p.eta x.1.val := by
  rw [literalPhysicalCollarTrial_child hk strip hp (shortScaleInv p.u x) e t ht,
    ← physicalTrialCentralState_raw_edge,
    ← physicalTrialCentralState_shortScaleInv]
  rfl

theorem physicalTrialCentralState_storage (hk : 0 < k)
    (V : RealAction (PlanarState k alpha)) (hVs : actionSymmetric V)
    (eta epsilon : ℝ) (x : PlanarState k alpha) :
    V (physicalTrialCentralState hk eta epsilon x) (physicalTrialCentralState hk eta epsilon x)-
      V x x=
      2*epsilon*V x (physicalTrialGenerator hk alpha eta x)+
        epsilon^2*V (physicalTrialGenerator hk alpha eta x)
          (physicalTrialGenerator hk alpha eta x) := by
  unfold physicalTrialCentralState
  rw [action_expand V hVs]
  ring

/-- Algebraic last-width absorption with its complete sign hypotheses.
The error coefficient is fixed before epsilon and may depend arbitrarily
on earlier geometry. -/
theorem physicalTrial_last_width_absorption {epsilon margin C S : ℝ}
    (he : 0 ≤ epsilon) (hm : 0 < margin) (hC : 0 < C) (hS : 0 ≤ S)
    (hbudget : epsilon ≤ margin/(2*C)) :
    -epsilon*margin*S+epsilon^2*C*S ≤ -epsilon*(margin/2)*S := by
  have hb := (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ) < 2) hC)).mp hbudget
  have hsmall : epsilon*C ≤ margin/2 := by linarith
  have h := mul_le_mul_of_nonneg_right hsmall (mul_nonneg he hS)
  nlinarith [h]

/-- One storage and one leading margin precede all physical widths.
The all-state finite remainder coefficient is selected only after u and
eta, and works for every later zeta/epsilon satisfying the literal bounds.
The receiver energy is deliberately absent from this conclusion. -/
theorem retainedCentralTrial_strict_budget_exists (hk : 0 < k)
    (strip : FullStripLift k) (ha : 0 < alpha) (ha' : alpha < 2/3) :
    ∃ V : RealAction (PlanarState k alpha), actionSymmetric V ∧ actionPositive V ∧
      ∃ margin : ℝ, 0 < margin ∧ ∀ u eta : ℝ,
      ∃ C : ℝ, 1 ≤ C ∧ ∀ p : Parameters, ∀ hp : Positive alpha p,
        p.u=u → p.eta=eta → p.eta ≤ physicalCapEtaWindow alpha →
        p.epsilon ≤ 1/4 → p.epsilon ≤ margin/(2*C) →
        ∀ x : PlanarState k alpha,
        normalizedRetainedCollarEnergy hk strip hp x+
          V (physicalTrialCentralState hk p.eta p.epsilon x)
            (physicalTrialCentralState hk p.eta p.epsilon x)-V x x ≤
              -p.epsilon*(margin/2)*stateSq x := by
  obtain ⟨V,hVs,hVp,margin,hm,hleading⟩ :=
    doubledPhysicalLeadingSupersolution_exists hk ha ha'
  refine ⟨V,hVs,hVp,margin,hm,?_⟩
  intro u eta
  obtain ⟨Ccollar,hCc,hcollar⟩ :=
    normalizedRetainedCollarEnergy_uniform_bound hk strip alpha u eta
  obtain ⟨Ccentral,hCg,hcentral⟩ := physicalTrial_central_quadratic_bound hk V eta
  let C := 2*Ccollar+Ccentral+1
  have hC : 1 ≤ C := by dsimp [C]; linarith
  refine ⟨C,hC,?_⟩
  intro p hp hu heta hetaWindow he hwidth x
  have hleading' := mul_le_mul_of_nonneg_left
    (hleading p hp hetaWindow x) hp.epsilon_pos.le
  have hcollar' := hcollar p hp hu heta he x
  have hcentral' :
      V (physicalTrialGenerator hk alpha p.eta x) (physicalTrialGenerator hk alpha p.eta x) ≤
        Ccentral*stateSq x := by
    rw [heta]
    exact hcentral x
  have hcentralScaled := mul_le_mul_of_nonneg_left hcentral' (sq_nonneg p.epsilon)
  have hstorage := physicalTrialCentralState_storage hk V hVs p.eta p.epsilon x
  have hS := stateSq_nonneg x
  have hspare : 0 ≤ p.epsilon^2*stateSq x := mul_nonneg (sq_nonneg _) hS
  have hfinite : normalizedRetainedCollarEnergy hk strip hp x+
      V (physicalTrialCentralState hk p.eta p.epsilon x)
        (physicalTrialCentralState hk p.eta p.epsilon x)-V x x ≤
      -p.epsilon*margin*stateSq x+p.epsilon^2*C*stateSq x := by
    dsimp [C]
    nlinarith [hleading',hcollar',hcentralScaled,hstorage,hspare]
  exact hfinite.trans (physicalTrial_last_width_absorption hp.epsilon_pos.le hm
    (by linarith : 0 < C) hS hwidth)

end RitzPk.Completion.Planar
