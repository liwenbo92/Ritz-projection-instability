import RitzPk.Completion.Planar.RetainedMaterial

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set MeasureTheory
open scoped BigOperators Classical

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

/-- A device for using a local density formula which reads only its
selected cell. It puts no equality condition on distinct retained cells. -/
def onePolynomialStrip (q : totalDegreeSpace 2 k) : StripField k :=
  ⟨fun _ => q,by intro i j x hi hj; rfl⟩

def retainedMaterialBase (P : Fin 4 → totalDegreeSpace 1 k) (i : Fin 10) :
    totalDegreeSpace 2 k :=
  (materialStripBase (P (retainedCollarEdgeIndex i))).val (retainedCollarCellIndex i)

def retainedMaterialDeviation (p : Parameters) (P : Fin 4 → totalDegreeSpace 1 k)
    (W : Fin 10 → totalDegreeSpace 2 k) (i : Fin 10) : totalDegreeSpace 2 k :=
  p.epsilon⁻¹ • (W i-retainedMaterialBase P i)

theorem retainedMaterialDeviation_reconstruct (hp : Positive alpha p)
    (P : Fin 4 → totalDegreeSpace 1 k) (W : Fin 10 → totalDegreeSpace 2 k) (i : Fin 10) :
    retainedMaterialBase P i+p.epsilon • retainedMaterialDeviation p P W i=W i := by
  rw [retainedMaterialDeviation,smul_smul,mul_inv_cancel₀ hp.epsilon_pos.ne',one_smul]
  abel

theorem retainedMaterialDeviation_cell (hp : Positive alpha p)
    (P : Fin 4 → totalDegreeSpace 1 k) (W : Fin 10 → totalDegreeSpace 2 k) (i : Fin 10) :
    ((materialStripBase (P (retainedCollarEdgeIndex i))+
      p.epsilon • onePolynomialStrip (retainedMaterialDeviation p P W i)).val
        (retainedCollarCellIndex i))=W i :=
  retainedMaterialDeviation_reconstruct hp P W i

def retainedLeadingEnergy (alpha : ℝ) (p : Parameters)
    (P : Fin 4 → totalDegreeSpace 1 k) (V : Fin 10 → totalDegreeSpace 2 k) : ℝ :=
  ∑ i : Fin 10, ∫ x in retainedMaterialCell alpha p i,
    collarLeadingDensity (literalCollarEdge p (retainedCollarEdgeIndex i))
      (literalCollarDisplacement alpha p (retainedCollarEdgeIndex i))
      (retainedCollarCellIndex i) (P (retainedCollarEdgeIndex i)) (onePolynomialStrip (V i)) x

def retainedErrorEnergy (alpha : ℝ) (p : Parameters)
    (P : Fin 4 → totalDegreeSpace 1 k) (V : Fin 10 → totalDegreeSpace 2 k) : ℝ :=
  ∑ i : Fin 10, ∫ x in retainedMaterialCell alpha p i,
    collarErrorDensity (literalCollarEdge p (retainedCollarEdgeIndex i))
      (literalCollarDisplacement alpha p (retainedCollarEdgeIndex i))
      (retainedCollarCellIndex i) (P (retainedCollarEdgeIndex i)) (onePolynomialStrip (V i)) x

def retainedNormalizedEnergy (alpha : ℝ) (p : Parameters)
    (P : Fin 4 → totalDegreeSpace 1 k) (V : Fin 10 → totalDegreeSpace 2 k) : ℝ :=
  ∑ i : Fin 10, ∫ x in retainedMaterialCell alpha p i,
    collarNormalizedDensity (literalCollarEdge p (retainedCollarEdgeIndex i))
      (literalCollarDisplacement alpha p (retainedCollarEdgeIndex i)) p.epsilon
      (retainedCollarCellIndex i) (P (retainedCollarEdgeIndex i)) (onePolynomialStrip (V i)) x

/-- All polynomial coordinates occur in the exact Jacobian identity. -/
theorem retainedMaterialEnergy_exact (hp : Positive alpha p)
    (P : Fin 4 → totalDegreeSpace 1 k) (W : Fin 10 → totalDegreeSpace 2 k) :
    retainedMaterialEnergy alpha p W=
      p.epsilon*retainedNormalizedEnergy alpha p P (retainedMaterialDeviation p P W) := by
  unfold retainedMaterialEnergy retainedNormalizedEnergy
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hpoint (x : E 2) := collarTrial_density_exact
    (literalCollarEdge p (retainedCollarEdgeIndex i))
    (literalCollarDisplacement alpha p (retainedCollarEdgeIndex i))
    (literalCollar_cross_nonzero hp (retainedCollarEdgeIndex i))
    hp.epsilon_pos hp.epsilon_lt (retainedCollarCellIndex i)
    (P (retainedCollarEdgeIndex i)) (onePolynomialStrip (retainedMaterialDeviation p P W i)) x
  simp only [retainedMaterialDeviation_cell hp P W i] at hpoint
  have heq := funext hpoint
  rw [← integral_const_mul]
  rw [heq,integral_const_mul]

theorem retainedLeadingEnergy_nonnegative (alpha : ℝ) (p : Parameters)
    (P : Fin 4 → totalDegreeSpace 1 k) (V : Fin 10 → totalDegreeSpace 2 k) :
    0 ≤ retainedLeadingEnergy alpha p P V := by
  apply Finset.sum_nonneg
  intro i hi
  apply integral_nonneg
  intro x
  exact div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (abs_nonneg _)

theorem retainedErrorEnergy_nonnegative (alpha : ℝ) (p : Parameters)
    (P : Fin 4 → totalDegreeSpace 1 k) (V : Fin 10 → totalDegreeSpace 2 k) :
    0 ≤ retainedErrorEnergy alpha p P V := by
  apply Finset.sum_nonneg
  intro i hi
  apply integral_nonneg
  intro x
  dsimp [collarErrorDensity]
  positivity

theorem retainedNormalizedEnergy_lower (hp : Positive alpha p)
    (P : Fin 4 → totalDegreeSpace 1 k) (V : Fin 10 → totalDegreeSpace 2 k) :
    retainedLeadingEnergy alpha p P V-p.epsilon*retainedErrorEnergy alpha p P V ≤
      retainedNormalizedEnergy alpha p P V := by
  unfold retainedLeadingEnergy retainedErrorEnergy retainedNormalizedEnergy
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i hi
  let edge := literalCollarEdge p (retainedCollarEdgeIndex i)
  let D := literalCollarDisplacement alpha p (retainedCollarEdgeIndex i)
  have hL := (collarLeadingDensity_continuous edge D (retainedCollarCellIndex i)
    (P (retainedCollarEdgeIndex i)) (onePolynomialStrip (V i))).continuousOn.integrableOn_compact
      (μ := volume) (retainedMaterialCell_compact alpha p i)
  have hR := (collarErrorDensity_continuous edge D (retainedCollarCellIndex i)
    (P (retainedCollarEdgeIndex i)) (onePolynomialStrip (V i))).continuousOn.integrableOn_compact
      (μ := volume) (retainedMaterialCell_compact alpha p i)
  have hN := (collarNormalizedDensity_continuous edge D p.epsilon (retainedCollarCellIndex i)
    (P (retainedCollarEdgeIndex i)) (onePolynomialStrip (V i))).continuousOn.integrableOn_compact
      (μ := volume) (retainedMaterialCell_compact alpha p i)
  rw [← integral_const_mul,← integral_sub hL (hR.const_mul p.epsilon)]
  exact integral_mono (hL.sub (hR.const_mul p.epsilon)) hN
    (collarNormalizedDensity_lower _ _ hp.epsilon_pos.le hp.epsilon_lt _ _ _)

theorem retainedNormalizedEnergy_upper (hp : Positive alpha p) (he : p.epsilon ≤ 1/2)
    (P : Fin 4 → totalDegreeSpace 1 k) (V : Fin 10 → totalDegreeSpace 2 k) :
    retainedNormalizedEnergy alpha p P V ≤
      retainedLeadingEnergy alpha p P V+p.epsilon*retainedErrorEnergy alpha p P V := by
  unfold retainedLeadingEnergy retainedErrorEnergy retainedNormalizedEnergy
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  let edge := literalCollarEdge p (retainedCollarEdgeIndex i)
  let D := literalCollarDisplacement alpha p (retainedCollarEdgeIndex i)
  have hL := (collarLeadingDensity_continuous edge D (retainedCollarCellIndex i)
    (P (retainedCollarEdgeIndex i)) (onePolynomialStrip (V i))).continuousOn.integrableOn_compact
      (μ := volume) (retainedMaterialCell_compact alpha p i)
  have hR := (collarErrorDensity_continuous edge D (retainedCollarCellIndex i)
    (P (retainedCollarEdgeIndex i)) (onePolynomialStrip (V i))).continuousOn.integrableOn_compact
      (μ := volume) (retainedMaterialCell_compact alpha p i)
  have hN := (collarNormalizedDensity_continuous edge D p.epsilon (retainedCollarCellIndex i)
    (P (retainedCollarEdgeIndex i)) (onePolynomialStrip (V i))).continuousOn.integrableOn_compact
      (μ := volume) (retainedMaterialCell_compact alpha p i)
  rw [← integral_const_mul,← integral_add hL (hR.const_mul p.epsilon)]
  exact integral_mono hN (hL.add (hR.const_mul p.epsilon))
    (collarNormalizedDensity_bound _ _ (literalCollar_cross_nonzero hp _)
      hp.epsilon_pos.le he _ _ _)

theorem retainedMaterialEnergy_normalized_error (hp : Positive alpha p) (he : p.epsilon ≤ 1/2)
    (P : Fin 4 → totalDegreeSpace 1 k) (W : Fin 10 → totalDegreeSpace 2 k) :
    |retainedMaterialEnergy alpha p W/p.epsilon-
      retainedLeadingEnergy alpha p P (retainedMaterialDeviation p P W)| ≤
        p.epsilon*retainedErrorEnergy alpha p P (retainedMaterialDeviation p P W) := by
  rw [retainedMaterialEnergy_exact hp P W]
  have hcancel : p.epsilon*retainedNormalizedEnergy alpha p P
      (retainedMaterialDeviation p P W)/p.epsilon=
        retainedNormalizedEnergy alpha p P (retainedMaterialDeviation p P W) := by
    field_simp [hp.epsilon_pos.ne']
  rw [hcancel]
  have hl := retainedNormalizedEnergy_lower hp P (retainedMaterialDeviation p P W)
  have hu := retainedNormalizedEnergy_upper hp he P (retainedMaterialDeviation p P W)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

namespace PhysicalModel
variable (R : PhysicalModel alpha p)

def retainedDeviation (P : Fin 4 → totalDegreeSpace 1 k)
    (U : R.geometry.Gauge R.traceGeometry k) : Fin 10 → totalDegreeSpace 2 k :=
  retainedMaterialDeviation p P (R.retainedMaterialRestriction k U).val

/-- Two-sided finite-width comparison for an arbitrary original field,
including the full independent source-cut modes. -/
theorem retained_energy_normalized_error (he : p.epsilon ≤ 1/2)
    (P : Fin 4 → totalDegreeSpace 1 k) (U : R.geometry.Gauge R.traceGeometry k) :
    |R.receiverRetainedEnergy U/p.epsilon-
      retainedLeadingEnergy alpha p P (R.retainedDeviation P U)| ≤
        p.epsilon*retainedErrorEnergy alpha p P (R.retainedDeviation P U) := by
  rw [R.retainedMaterialRestriction_energy]
  exact retainedMaterialEnergy_normalized_error R.positive he P _

/-- A genuine lower estimate on the original complete bare energy. The
nonnegative eight-cell receiver is discarded only for this inequality. -/
theorem bare_retained_leading_lower (hk : 0 < k) (he : p.epsilon ≤ 1/2)
    (P : Fin 4 → totalDegreeSpace 1 k) (U : R.geometry.Gauge R.traceGeometry k) :
    retainedLeadingEnergy alpha p P (R.retainedDeviation P U)-
      p.epsilon*retainedErrorEnergy alpha p P (R.retainedDeviation P U) ≤
        (R.response k hk).bare U U/p.epsilon := by
  have hl := (abs_le.mp (R.retained_energy_normalized_error he P U)).1
  have hr : 0 ≤ matchedEnergy (R.receiverRestriction k U) (R.receiverRestriction k U) := by
    simp only [matchedEnergy,real_inner_self_eq_norm_sq]
    apply Finset.sum_nonneg
    intro i hi
    exact integral_nonneg (fun z => sq_nonneg _)
  have hb : R.receiverRetainedEnergy U ≤ (R.response k hk).bare U U := by
    rw [R.bare_receiver_split hk]
    linarith
  have hb' := div_le_div_of_nonneg_right hb R.positive.epsilon_pos.le
  linarith

end PhysicalModel
end RitzPk.Completion.Planar
