import RitzPk.Completion.Planar.StationaryControlBounds
import RitzPk.Completion.Planar.EtaGeometryBounds
import RitzPk.Completion.Planar.TrajectoryVariations
import RitzPk.Completion.Planar.ShortReflection

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set MeasureTheory
open scoped BigOperators Classical

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

theorem stripPair_controls_coefficientSq (hk : 0 < k) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ q : totalDegreeSpace 1 k,
      coefficientSq q ≤ C*stripPair k q q := by
  letI := totalDegreeSpace_finiteDimensional 1 k
  have hpos : actionPositive (stripAction k) := by
    intro q hq
    rw [stripAction_apply]
    exact stripPair_positive hk q hq
  obtain ⟨C,hC,hbound⟩ := action_domination_exists (stripAction k) (trialLineCoefficientAction k)
    (stripAction_symmetric k) hpos
  exact ⟨C,hC,fun q => by
    simpa only [trialLineCoefficientAction_diagonal,stripAction_apply] using hbound q⟩

namespace PhysicalModel
variable (R : PhysicalModel alpha p) (hk : 0 < k)

def retainedCollarMismatch (U : R.geometry.Gauge R.traceGeometry k) (e : Fin 4) :
    totalDegreeSpace 1 k :=
  materialStripMismatch hk
    (collarGeometricCenter (literalCollarEdge p e) (literalCollarDisplacement alpha p e))
    (R.retainedRootTrace hk U e) (R.retainedRawCentralVelocity hk U e)

def retainedCollarMinimum (U : R.geometry.Gauge R.traceGeometry k) (e : Fin 4) : ℝ :=
  collarMinimumEnergy hk (literalCollarEdge p e) (literalCollarDisplacement alpha p e)
    (R.retainedRootTrace hk U e) (R.retainedRawCentralVelocity hk U e)

theorem retainedCollarMinimum_nonnegative (U : R.geometry.Gauge R.traceGeometry k)
    (e : Fin 4) : 0 ≤ R.retainedCollarMinimum hk U e := by
  unfold retainedCollarMinimum collarMinimumEnergy
  have hh := collarGeometricHeight_positive (literalCollarEdge p e)
    (literalCollarDisplacement alpha p e) (literalCollar_cross_nonzero R.positive e)
  exact add_nonneg (mul_nonneg hh.le (lineL2_nonneg _))
    (mul_nonneg (inv_nonneg.mpr hh.le) (stripPair_nonneg hk _))

theorem retainedCollarMinimum_le_leading (U : R.geometry.Gauge R.traceGeometry k)
    (e : Fin 4) : R.retainedCollarMinimum hk U e ≤ R.sourceMidpointLeadingTotal hk U := by
  have h := Finset.single_le_sum (fun j hj => R.retainedCollarMinimum_nonnegative hk U j)
    (Finset.mem_univ e)
  exact h.trans (R.sourceMidpoint_full_leading_lower hk U)

theorem retainedMismatch_weighted_le_minimum (U : R.geometry.Gauge R.traceGeometry k)
    (e : Fin 4) :
    (physicalEdgeHeight alpha p.u p.eta e)⁻¹*
      stripPair k (R.retainedCollarMismatch hk U e) (R.retainedCollarMismatch hk U e) ≤
        R.retainedCollarMinimum hk U e := by
  unfold retainedCollarMinimum collarMinimumEnergy
  rw [literalCollar_height]
  exact le_add_of_nonneg_left
    (mul_nonneg (physicalEdgeHeight_positive R.positive e).le (lineL2_nonneg _))

theorem retainedMismatch_stripPair_le_minimum (U : R.geometry.Gauge R.traceGeometry k)
    (e : Fin 4) :
    stripPair k (R.retainedCollarMismatch hk U e) (R.retainedCollarMismatch hk U e) ≤
      R.retainedCollarMinimum hk U e := by
  let H := physicalEdgeHeight alpha p.u p.eta e
  let S := stripPair k (R.retainedCollarMismatch hk U e) (R.retainedCollarMismatch hk U e)
  have hH : 0 < H := physicalEdgeHeight_positive R.positive e
  have hS : 0 ≤ S := stripPair_nonneg hk _
  have hmul : H*S ≤ S := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (physicalEdgeHeight_le_one R.positive e) hS
  calc
    S = H⁻¹*(H*S) := by rw [← mul_assoc,inv_mul_cancel₀ hH.ne',one_mul]
    _ ≤ H⁻¹*S := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hH.le)
    _ ≤ R.retainedCollarMinimum hk U e := R.retainedMismatch_weighted_le_minimum hk U e

/-- The exact F-height is retained rather than bounded by one. -/
theorem retainedMismatch_F_penalty (U : R.geometry.Gauge R.traceGeometry k) :
    stripPair k (R.retainedCollarMismatch hk U 0) (R.retainedCollarMismatch hk U 0) ≤
      ((1-alpha)*p.eta)*R.sourceMidpointLeadingTotal hk U := by
  let H := physicalEdgeHeight alpha p.u p.eta 0
  let S := stripPair k (R.retainedCollarMismatch hk U 0) (R.retainedCollarMismatch hk U 0)
  have hH : 0 < H := physicalEdgeHeight_positive R.positive 0
  have h := (R.retainedMismatch_weighted_le_minimum hk U 0).trans
    (R.retainedCollarMinimum_le_leading hk U 0)
  have hheight : H=(1-alpha)*p.eta := by
    simpa only [H,Matrix.cons_val_zero] using physicalEdgeHeight_formula R.positive 0
  calc
    S = H*(H⁻¹*S) := by rw [← mul_assoc,mul_inv_cancel₀ hH.ne',one_mul]
    _ ≤ H*R.sourceMidpointLeadingTotal hk U := mul_le_mul_of_nonneg_left h hH.le
    _ = _ := by rw [hheight]

theorem retainedCollarMismatch_root_correction (x : PlanarState k alpha)
    (U : R.geometry.Gauge R.traceGeometry k)
    (hU : (R.response k hk).root U=R.normalizedRoot hk x) (e : Fin 4) :
    R.retainedCollarMismatch hk U e=R.retainedRawCentralVelocity hk U e+
      etaRootCorrectionLinear hk alpha p.u p.eta e x := by
  unfold retainedCollarMismatch materialStripMismatch
  rw [R.retainedRootTrace_normalizedRoot hk x U hU e,
    etaRootCorrectionLinear_apply,etaCollarCenter_eq_literal R.positive e]
  abel

theorem retainedRawVelocity_square_sum_bound (x : PlanarState k alpha)
    (U : R.geometry.Gauge R.traceGeometry k)
    (hU : (R.response k hk).root U=R.normalizedRoot hk x) :
    (∑ e : Fin 4, coefficientSq (R.retainedRawCentralVelocity hk U e)) ≤
      2*((∑ e : Fin 4, coefficientSq (R.retainedCollarMismatch hk U e))+
        ∑ e : Fin 4, coefficientSq (etaRootCorrectionLinear hk alpha p.u p.eta e x)) := by
  have hlocal (e : Fin 4) : coefficientSq (R.retainedRawCentralVelocity hk U e) ≤
      2*(coefficientSq (R.retainedCollarMismatch hk U e)+
        coefficientSq (etaRootCorrectionLinear hk alpha p.u p.eta e x)) := by
    have he : R.retainedRawCentralVelocity hk U e=R.retainedCollarMismatch hk U e+
        -etaRootCorrectionLinear hk alpha p.u p.eta e x := by
      rw [R.retainedCollarMismatch_root_correction hk x U hU e]
      abel
    rw [he]
    exact (coefficientSq_add_le _ _).trans_eq (by rw [coefficientSq_neg])
  have hsum := Finset.sum_le_sum (fun e (_ : e ∈ (Finset.univ : Finset (Fin 4))) => hlocal e)
  rw [← Finset.mul_sum,Finset.sum_add_distrib] at hsum
  exact hsum

end PhysicalModel

/-- The strip coefficient constant depends only on the fixed degree,
before all four physical parameters and every arbitrary gauge field. -/
theorem retainedMismatch_coefficient_bound (hk : 0 < k) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (alpha : ℝ) (p : Parameters) (R : PhysicalModel alpha p)
      (U : R.geometry.Gauge R.traceGeometry k),
      (∑ e : Fin 4, coefficientSq (R.retainedCollarMismatch hk U e)) ≤
        C*R.sourceMidpointLeadingTotal hk U := by
  obtain ⟨C,hC,hbound⟩ := stripPair_controls_coefficientSq hk
  refine ⟨C,hC,?_⟩
  intro alpha p R U
  calc
    _ ≤ ∑ e : Fin 4, C*R.retainedCollarMinimum hk U e := by
      apply Finset.sum_le_sum
      intro e he
      exact (hbound _).trans
        (mul_le_mul_of_nonneg_left (R.retainedMismatch_stripPair_le_minimum hk U e)
          (le_trans zero_le_one hC))
    _ = C*(∑ e : Fin 4, R.retainedCollarMinimum hk U e) := by rw [Finset.mul_sum]
    _ ≤ C*R.sourceMidpointLeadingTotal hk U :=
      mul_le_mul_of_nonneg_left (R.sourceMidpoint_full_leading_lower hk U)
        (le_trans zero_le_one hC)

/-- Complete central velocity control with a constant selected after u
but before eta and all later physical choices. This is a leading-energy
estimate on every actual full root fibre, before stationary minimization. -/
theorem normalizedCentralVelocity_leading_eta_uniform (hk : 0 < k) {u : ℝ} (hu : 0 < u) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (p : Parameters) (R : PhysicalModel alpha p), p.u=u →
      ∀ (x : PlanarState k alpha) (U : R.geometry.Gauge R.traceGeometry k),
        (R.response k hk).root U=R.normalizedRoot hk x →
        stateSq (R.normalizedCentralVelocity hk x U) ≤
          A*(R.sourceMidpointLeadingTotal hk U+stateSq x) := by
  obtain ⟨Craw,hCraw,hraw⟩ := rawVelocity_stateSq_bound (alpha := alpha) hk hu
  obtain ⟨Cstrip,hCstrip,hstrip⟩ := retainedMismatch_coefficient_bound hk
  obtain ⟨Croot,hCroot,hroot⟩ := etaRootCorrection_uniform_bound (alpha := alpha) hk u
  refine ⟨max 1 (2*Craw*(Cstrip+Croot)),le_max_left _ _,?_⟩
  intro p R hu' x U hU
  have hL0 := R.sourceMidpointLeadingTotal_nonnegative hk U
  have hX0 := stateSq_nonneg x
  have hroot' : (∑ e : Fin 4,
      coefficientSq (etaRootCorrectionLinear hk alpha p.u p.eta e x)) ≤ Croot*stateSq x := by
    simpa only [hu'] using hroot p.eta R.positive.eta_pos.le
      (by linarith [R.positive.eta_lt]) x
  have hraw' : stateSq (R.normalizedCentralVelocity hk x U) ≤
      Craw*(∑ e : Fin 4, coefficientSq (R.retainedRawCentralVelocity hk U e)) := by
    have h := hraw (R.normalizedCentralVelocity hk x U)
      (p.epsilon⁻¹*R.geometry.rawChild R.traceGeometry k (R.childIndex 0) U R.traceGeometry.anchor)
    simpa only [← hu',← R.retainedRawCentralVelocity_normalized hk x U hU] using h
  have hsum := R.retainedRawVelocity_square_sum_bound hk x U hU
  have hm := hstrip alpha p R U
  have hinner : (∑ e : Fin 4, coefficientSq (R.retainedRawCentralVelocity hk U e)) ≤
      2*(Cstrip+Croot)*(R.sourceMidpointLeadingTotal hk U+stateSq x) := by
    have hs0 : 0 ≤ Cstrip := le_trans zero_le_one hCstrip
    have hr0 : 0 ≤ Croot := le_trans zero_le_one hCroot
    nlinarith [mul_nonneg hs0 hX0,mul_nonneg hr0 hL0]
  calc
    _ ≤ Craw*(∑ e : Fin 4, coefficientSq (R.retainedRawCentralVelocity hk U e)) := hraw'
    _ ≤ Craw*(2*(Cstrip+Croot)*(R.sourceMidpointLeadingTotal hk U+stateSq x)) :=
      mul_le_mul_of_nonneg_left hinner (le_trans zero_le_one hCraw)
    _ = (2*Craw*(Cstrip+Croot))*(R.sourceMidpointLeadingTotal hk U+stateSq x) := by ring
    _ ≤ max 1 (2*Craw*(Cstrip+Croot))*(R.sourceMidpointLeadingTotal hk U+stateSq x) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (add_nonneg hL0 hX0)

end RitzPk.Completion.Planar
