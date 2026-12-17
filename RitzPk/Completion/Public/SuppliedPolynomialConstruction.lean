import RitzPk.Completion.Public.SuppliedPolynomialClock
import RitzPk.Completion.Public.SuppliedNormalizedChildren
import RitzPk.Completion.Public.SuppliedLocalizedConstruction
import RitzPk.Completion.Public.SuppliedLocalizedEstimates
import RitzPk.Completion.Public.SuppliedOriginalApproximation
import RitzPk.Completion.Public.SuppliedWindowConstruction

/-!+# Actual polynomial M04 on the original-domain supplied family

All geometric data, compact support, source constants and the child jet
factor are constructed before grading. The literal linear source clock
uses one intermediate subpower exponent. The original-mesh C2 interpolants
survive the actual full-space inclusion into this same replacement; no
all-Omega exhaustion or completed-mesh approximation premise is added.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Public.SuppliedPolynomial
open Set Filter AvailableScales SuppliedLocalized
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open scoped Topology Distributions ENNReal

variable {d q k : ℕ} {Ω O : TopologicalSpace.Opens (E d)}

/-- The reference normalization leaves the physical input unchanged.
The produced normalized record retains its literal squared energy bound,
which pays the same source-norm decay clock as the raw insertion. -/
theorem normalized_energy_decay
    {B : SuppliedMappedFamily Ω} {P : ControlledPolynomialSupply O B q}
    {H : HostSelection O B} {hd : 2≤d} {C : SuppliedNormalized.InsertionConstants}
    {Lnew factor : ℝ} {m n : ℕ}
    (Y : NormalizedInsertion B P H k hd C Lnew factor m n)
    (hd3 : 3≤d) {ell : ℝ} (hell : 0<ell)
    (ht : 0≤log₂ (ell/(B.mesh m).maxDiameter))
    (hgate : (max (log₂ (C.normBase^2)) 0+2)*(n : ℝ)≤
      log₂ (ell/(B.mesh m).maxDiameter)) :
    ‖H01_gradient (B.domain m) (H01_test _ Y.certificate.input)‖≤
      Real.sqrt (C.energy^2*ell^(d-2))*(1/2 : ℝ)^n := by
  have hH := (Geometry.FixedChart.diameters_pos (by omega : 0<d) (B.mesh m)).2
  have hβ : 0<C.normBase^2 := sq_pos_of_pos (zero_lt_one.trans C.normBase_gt_one)
  have hbound : ‖H01_gradient (B.domain m) (H01_test _ Y.certificate.input)‖^2≤
      C.energy^2*((B.mesh m).maxDiameter)^(d-2)*(C.normBase^2)^n := by
    have hb := pow_le_pow_left₀ (Metric.diam_nonneg : 0≤hostSize B H m)
      (hostSize_bounds B H m).2 (d-2)
    have hh := mul_le_mul_of_nonneg_right hb (sq_nonneg (C.energy*C.normBase^n))
    apply Y.energy.trans
    rw [SuppliedInsertion.square_norm_base] at hh
    convert! hh using 1 <;> ring!
  apply norm_decay_of_squared_energy
    (delta := (B.mesh m).maxDiameter) (t := log₂ (ell/(B.mesh m).maxDiameter)) (q := 0)
    (d-2) n (norm_nonneg _) (sq_nonneg C.energy) hell hβ
  · simpa only [add_zero] using (recover_smaller_scale hell hH).symm
  · exact hbound
  · have he : (1 : ℝ)≤(d-2 : ℕ) := by exact_mod_cast (show 1≤d-2 by omega)
    have hh := mul_le_mul_of_nonneg_right he ht
    simpa only [add_zero] using hgate.trans (by simpa only [one_mul] using hh)

/-- Complete additive producer of the unchanged original M04 contract.
The original public wrapper is integrated only after bounded review of
the localized bank, actual child normalization, approximation and clock. -/
theorem polynomial_completion_from_seed (S : EnclosedSeed d k)
    (hd : 2≤d) (hk : 1≤k) (hq : 1≤q)
    (O : TopologicalSpace.Opens (E d)) (hne : (O : Set (E d)).Nonempty)
    (B : SuppliedMappedFamily Ω) (P : ControlledPolynomialSupply O B q)
    (ell : ℝ) (hell : 0<ell) (D : DyadicSupply B ell) (subpower : B.Subpower) :
    ∃ C : StructuralConstants d Ω,C.support⊆(O : Set (E d)) ∧
      ∃ derivativeFactor : ℝ,1≤derivativeFactor ∧
      ∀Λ ν : ℝ,0<Λ → 1<ν →
      ∃ F : StrongFamily Ω k hd .nonnegative C ell Λ ν,
        ∃ offset slope : ℕ,1≤ slope ∧
        ∃ R : ∀J,OneHostReplacement (B.mesh (linearLevel offset slope J)),
          (∀J,F.stage J=.mapped (B.domain (linearLevel offset slope J)) (R J).mesh) ∧
          (∀J,(R J).mesh.PolynomialGeometryOn q) ∧
          (∀j : ℕ,2≤j → j≤q → ∀J i x,
            x∈((R J).mesh.T i).refCell →
              ‖iteratedFDeriv ℝ j ((R J).mesh.T i).forward x‖≤
                derivativeFactor*P.forwardConstant j*(Metric.diam ((R J).mesh.T i).cell)^j) ∧
          (∀u : H01 O,Tendsto (fun J=>‖H01_gradient Ω
            (H01_inclusion P.originalInside u-
              (F.stage J).ambientOperator Ω (F.inner J) hd
                (H01_inclusion P.originalInside u))‖) atTop (𝓝 0)) := by
  classical
  obtain ⟨H⟩ := hostSelection_exists B P hne
  obtain ⟨bank⟩ := localizedInsertionBank_of_enclosedSeed S hd hk B P H
  obtain ⟨Lnew,factor,hLnew,hfactor,hinsert⟩ := normalized_insertions_exists hd B P H bank
  let C := structuralConstants B P H hd bank ell
  refine ⟨C,H.insideOriginal,factor,hfactor,?_⟩
  intro Λ ν hΛ hν
  obtain ⟨W⟩ := clock_exists hd B ell Λ ν bank.constants.alpha bank.constants.rho
    (bank.constants.normBase^2) hell hΛ hν bank.constants.alpha_pos
    bank.constants.rho_pos bank.constants.rho_lt_one D subpower bank.onset
  let index := linearLevel W.linear.offset W.linear.slope
  let Y (J : ℕ) := Classical.choice (hinsert (index J) (W.linear.ready J) J)
  have hH (J : ℕ) : 0<(B.mesh (index J)).maxDiameter :=
    (Geometry.FixedChart.diameters_pos (by omega : 0<d) (B.mesh (index J))).2
  have hμ (J : ℕ) : 0<(Y J).replacement.mesh.minDiameter :=
    (Geometry.FixedChart.diameters_pos (by omega : 0<d) (Y J).replacement.mesh).1
  have hmax (J : ℕ) : 0≤(Y J).replacement.mesh.maxDiameter :=
    (Geometry.FixedChart.diameters_pos (by omega : 0<d) (Y J).replacement.mesh).2.le
  have hgradeOld (J : ℕ) : Λ*((B.mesh (index J)).maxDiameter)^ν≤
      (Y J).replacement.mesh.minDiameter :=
    actual_minimum_budget hd B W bank.constants.alpha_pos bank.constants.alpha_le_one
      bank.constants.rho_pos bank.constants.rho_lt_one.le J
      (hostSize_bounds B H (index J)).1 (Y J).minimum
  have hgrade (J : ℕ) : Λ*((Y J).replacement.mesh.maxDiameter)^ν≤
      (Y J).replacement.mesh.minDiameter :=
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (hmax J) (Y J).replacement.maximumUpper (by linarith : 0≤ν))
      hΛ.le).trans (hgradeOld J)
  have hsmall (J : ℕ) : (B.mesh (index J)).maxDiameter≤ell := by
    apply SuppliedScale.size_le_unit_of_time_nonneg hell (hH J)
    have hh := (le_div_iff₀ log_two_pos).mp (W.linear.time_nonneg J)
    simpa only [zero_mul] using! hh
  obtain ⟨L,hL,hlogBound⟩ := SuppliedWindow.exists_linear_log_constant hell hΛ
    (zero_lt_one.trans hν) W.linear.linearConstant_pos
  have hlog (J : ℕ) : logScale ell (Y J).replacement.mesh.minDiameter≤L*(1+(J : ℝ)) :=
    hlogBound J _ _ (hH J) (hsmall J)
      ((Y J).replacement.mesh.minDiameter_le_maxDiameter.trans (Y J).replacement.maximumUpper)
      (hgradeOld J) (W.linear.linearTime J)
  have hgrowth (J : ℕ) : C.signal*C.growth^J≤((Y J).certificate.output hd).toReal := by
    have hh := ((Y J).certificate.output_bound hd bank.constants.reaction_pos).2
    change (bank.constants.signal/bank.constants.reaction)*bank.constants.gamma^J≤_
    convert hh using 1 <;> ring
  have hcofinal : Tendsto index atTop atTop :=
    linearLevel_tendsto W.linear.offset W.linear.slope W.linear.slope_pos
  have hmaxlim : Tendsto (fun J=>(Y J).replacement.mesh.maxDiameter) atTop (𝓝 0) :=
    squeeze_zero hmax (fun J=>(Y J).replacement.maximumUpper) (B.fine.comp hcofinal)
  let F : StrongFamily Ω k hd .nonnegative C ell Λ ν := {
    stage := fun J=>.mapped (B.domain (index J)) (Y J).replacement.mesh
    inner := fun J=>B.inside (index J)
    source := fun J=>(Y J).certificate.input
    sourceSupport := fun J=>(Y J).certificate.support
    supportInside := fun J=>bank.supportInside (index J) (W.linear.ready J)
    sourceSign := fun _ J=>(Y J).positive
    sourceUnit := fun J=>(Y J).certificate.unit
    shape := fun J=>(Y J).shape
    minimumPos := fun J _=>hμ J
    grading := fun J _=>hgrade J
    maximumTendsToZero := hmaxlim
    logConstant := L
    logConstant_pos := hL
    linearLog := fun J _=>hlog J
    growth := fun J _=>hgrowth J
    energy := fun hd3 J _=>normalized_energy_decay (Y J) hd3 hell
      (W.linear.time_nonneg J) (W.linear.energyGate J)
    allLogPowers := by
      intro p hp
      have hh := same_sequence_polylog (γ := C.growth) (c := C.signal) (B := L)
        (hMin := fun J=>(Y J).replacement.mesh.minDiameter/ell)
        (inputNorm := fun _=>1) (outputNorm := fun J=>((Y J).certificate.output hd).toReal)
        C.growth_gt_one C.signal_pos hL (fun _ _=>rfl)
        (fun J _=>hlog J) (fun J _=>hgrowth J) p hp
      simpa only [logScale,mul_one] using! hh.1 }
  refine ⟨F,W.linear.offset,W.linear.slope,W.linear.slope_pos,
    (fun J=>(Y J).replacement),(fun _=>rfl),(fun J=>(Y J).polynomial),?_,?_⟩
  · intro j hj hjq J i x hx
    exact (Y J).forwardDerivative j hj hjq i x hx
  · exact SuppliedOriginalApproximation.gradientConverges_on_original_replacements
      hd B P k hk index hcofinal (fun J=>(Y J).replacement)

end RitzPk.Completion.Public.SuppliedPolynomial
