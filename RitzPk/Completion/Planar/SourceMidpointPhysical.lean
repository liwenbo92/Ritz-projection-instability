import RitzPk.Completion.Planar.SourceMidpointPartition

/-!
# Actual physical lower and error bounds from the fixed midpoint charts

The ten-cell retained energy equals epsilon times the fixed-chart
normalized energy for every original full field. The two-sided error
and the sharp leading minimum therefore give a lower bound on the
actual complete bare energy, with the receiver discarded solely by its
proved nonnegativity. Every root/raw central trace and every independent
source-cut coefficient remains in the formula.

The explicit remainder depends on the full field. These finite-width
identities do not themselves assert uniformity for changing minimizers,
convergence of controls, or the original global recovery assertion.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set MeasureTheory
open scoped BigOperators Classical

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

namespace PhysicalModel
variable (R : PhysicalModel alpha p) (hk : 0 < k)

def sourceMidpointLeadingTotal (U : R.geometry.Gauge R.traceGeometry k) : ℝ :=
  ∑ e : Fin 4, sourceMidpointLeadingEnergy (literalCollarEdge p e)
    (literalCollarDisplacement alpha p e) (RitzPk.PlanarGeometry.cutWeight alpha p.eta) e
      (R.retainedRootTrace hk U e) (R.sourceMidpointField hk U e)

def sourceMidpointErrorTotal (U : R.geometry.Gauge R.traceGeometry k) : ℝ :=
  ∑ e : Fin 4, sourceMidpointErrorEnergy (literalCollarEdge p e)
    (literalCollarDisplacement alpha p e) (RitzPk.PlanarGeometry.cutWeight alpha p.eta) e
      (R.retainedRootTrace hk U e) (R.sourceMidpointField hk U e)

def sourceMidpointNormalizedTotal (U : R.geometry.Gauge R.traceGeometry k) : ℝ :=
  ∑ e : Fin 4, sourceMidpointNormalizedEnergy (literalCollarEdge p e)
    (literalCollarDisplacement alpha p e) (RitzPk.PlanarGeometry.cutWeight alpha p.eta)
      p.epsilon e (R.retainedRootTrace hk U e) (R.sourceMidpointField hk U e)

theorem sourceMidpointLeadingTotal_nonnegative (U : R.geometry.Gauge R.traceGeometry k) :
    0 ≤ R.sourceMidpointLeadingTotal hk U := by
  exact Finset.sum_nonneg (fun e he => sourceMidpointLeadingEnergy_nonnegative _ _ _ _ _ _)

theorem sourceMidpointErrorTotal_nonnegative (U : R.geometry.Gauge R.traceGeometry k) :
    0 ≤ R.sourceMidpointErrorTotal hk U := by
  exact Finset.sum_nonneg (fun e he => sourceMidpointErrorEnergy_nonnegative _ _ _ _ _ _)

/-- Exact finite-width physical identity, with no varying-field or
minimizer assumption. The full original cut-cell restrictions determine
all four fixed refined competitors in the right-hand side. -/
theorem sourceMidpoint_retained_energy_exact (he : p.epsilon ≤ 1/6)
    (U : R.geometry.Gauge R.traceGeometry k) :
    R.receiverRetainedEnergy U=p.epsilon*R.sourceMidpointNormalizedTotal hk U := by
  rw [R.sourceMidpoint_energy_partition he U]
  simp_rw [R.sourceMidpoint_cell_energy_exact hk he U]
  simp only [sourceMidpointNormalizedTotal,sourceMidpointNormalizedEnergy,Finset.mul_sum]

theorem sourceMidpointNormalizedTotal_bounds (he : p.epsilon ≤ 1/6)
    (U : R.geometry.Gauge R.traceGeometry k) :
    R.sourceMidpointLeadingTotal hk U-p.epsilon*R.sourceMidpointErrorTotal hk U ≤
        R.sourceMidpointNormalizedTotal hk U ∧
      R.sourceMidpointNormalizedTotal hk U ≤
        R.sourceMidpointLeadingTotal hk U+p.epsilon*R.sourceMidpointErrorTotal hk U := by
  have hw := sourceCutWeight_mem R.positive
  have h (e : Fin 4) := sourceMidpointNormalizedEnergy_bounds
    (literalCollarEdge p e) (literalCollarDisplacement alpha p e)
    ⟨hw.1.le,hw.2.le⟩ R.positive.epsilon_pos.le he e
      (R.retainedRootTrace hk U e) (R.sourceMidpointField hk U e)
  constructor
  · unfold sourceMidpointLeadingTotal sourceMidpointErrorTotal sourceMidpointNormalizedTotal
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum (fun e he => (h e).1)
  · unfold sourceMidpointLeadingTotal sourceMidpointErrorTotal sourceMidpointNormalizedTotal
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun e he => (h e).2)

theorem sourceMidpoint_retained_energy_error (he : p.epsilon ≤ 1/6)
    (U : R.geometry.Gauge R.traceGeometry k) :
    |R.receiverRetainedEnergy U/p.epsilon-R.sourceMidpointLeadingTotal hk U| ≤
      p.epsilon*R.sourceMidpointErrorTotal hk U := by
  rw [R.sourceMidpoint_retained_energy_exact hk he U]
  have hcancel : p.epsilon*R.sourceMidpointNormalizedTotal hk U/p.epsilon=
      R.sourceMidpointNormalizedTotal hk U := by field_simp [R.positive.epsilon_pos.ne']
  rw [hcancel]
  obtain ⟨hl,hu⟩ := R.sourceMidpointNormalizedTotal_bounds hk he U
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- The original whole bare energy, including its actual receiver,
controls the sharp four-collar minimum up to the explicit full-field
remainder. This is not the limiting lower inequality yet. -/
theorem sourceMidpoint_bare_sharp_lower (he : p.epsilon ≤ 1/6)
    (U : R.geometry.Gauge R.traceGeometry k) :
    (∑ e : Fin 4, collarMinimumEnergy hk (literalCollarEdge p e)
      (literalCollarDisplacement alpha p e) (R.retainedRootTrace hk U e)
        (R.retainedRawCentralVelocity hk U e))-
      p.epsilon*R.sourceMidpointErrorTotal hk U ≤
        (R.response k hk).bare U U/p.epsilon := by
  have hsharp := R.sourceMidpoint_full_leading_lower hk U
  have herr := (abs_le.mp (R.sourceMidpoint_retained_energy_error hk he U)).1
  have hretained : R.receiverRetainedEnergy U ≤ (R.response k hk).bare U U := by
    rw [R.bare_receiver_split hk]
    exact le_add_of_nonneg_right (matchedEnergy_self_nonneg (R.receiverRestriction k U))
  have hbare := div_le_div_of_nonneg_right hretained R.positive.epsilon_pos.le
  change _ ≤ R.sourceMidpointLeadingTotal hk U at hsharp
  linarith

end PhysicalModel
end RitzPk.Completion.Planar
