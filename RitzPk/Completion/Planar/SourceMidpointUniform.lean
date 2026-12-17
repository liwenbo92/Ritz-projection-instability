import RitzPk.Completion.Planar.SourceMidpointCoercivity

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set MeasureTheory
open scoped BigOperators Classical

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

def sourceMidpointThreshold (delta : Fin 4 → ℝ) : ℝ :=
  min (delta 0) (min (delta 1) (min (delta 2) (delta 3)))

theorem sourceMidpointThreshold_positive (delta : Fin 4 → ℝ) (h : ∀ e, 0 < delta e) :
    0 < sourceMidpointThreshold delta :=
  lt_min (h 0) (lt_min (h 1) (lt_min (h 2) (h 3)))

theorem sourceMidpointThreshold_le (delta : Fin 4 → ℝ) (e : Fin 4) :
    sourceMidpointThreshold delta ≤ delta e := by
  have h0 : sourceMidpointThreshold delta ≤ delta 0 := min_le_left _ _
  have h1 : sourceMidpointThreshold delta ≤ min (delta 1) (min (delta 2) (delta 3)) :=
    min_le_right _ _
  fin_cases e
  · exact h0
  · exact h1.trans (min_le_left _ _)
  · exact (h1.trans (min_le_right _ _)).trans (min_le_left _ _)
  · exact (h1.trans (min_le_right _ _)).trans (min_le_right _ _)

theorem sourceMidpointNormalizedEnergy_nonnegative (edge D : E 2) {w epsilon : ℝ}
    (hw : w ∈ Icc (0:ℝ) 1) (he : 0 ≤ epsilon) (he6 : epsilon ≤ 1/6)
    (e : Fin 4) (q : totalDegreeSpace 1 k) (V : RitzPk.Strip.RefinedField k) :
    0 ≤ sourceMidpointNormalizedEnergy edge D w epsilon e q V := by
  apply Finset.sum_nonneg
  intro j hj
  apply integral_nonneg
  intro x
  have ht := (sourceMidpointTangentialFactor_bounds hw he he6 e j).1
  exact div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
    (mul_nonneg (by linarith) (abs_nonneg _))

/-- One common constant and threshold for all four complete fields.
Every state and every epsilon is quantified after those choices. -/
theorem sourceMidpoint_four_relative_error (hk : 0 < k) (edge D : Fin 4 → E 2)
    (hED : ∀ e, planeCross (edge e) (D e)≠0) {w : ℝ} (hw : w ∈ Icc (0:ℝ) 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1/6 ∧
      ∀ (epsilon : ℝ), 0 ≤ epsilon → epsilon ≤ delta →
      ∀ (q : Fin 4 → totalDegreeSpace 1 k) (V : Fin 4 → RitzPk.Strip.RefinedField k),
        |(∑ e : Fin 4, sourceMidpointNormalizedEnergy (edge e) (D e) w epsilon e (q e) (V e))-
          ∑ e : Fin 4, sourceMidpointLeadingEnergy (edge e) (D e) w e (q e) (V e)| ≤
          epsilon*C*((∑ e : Fin 4,
            sourceMidpointNormalizedEnergy (edge e) (D e) w epsilon e (q e) (V e))+
              ∑ e : Fin 4, coefficientSq (q e)) := by
  have hlocal (e : Fin 4) := sourceMidpointNormalizedEnergy_relative_error hk
    (edge e) (D e) (hED e) hw e
  choose C hC delta hd hd6 hbound using hlocal
  have hCsum (e : Fin 4) : C e ≤ ∑ j : Fin 4, C j :=
    Finset.single_le_sum (fun j hj => le_trans zero_le_one (hC j)) (Finset.mem_univ e)
  refine ⟨∑ e : Fin 4, C e,(hC 0).trans (hCsum 0),sourceMidpointThreshold delta,
    sourceMidpointThreshold_positive delta hd,
    (sourceMidpointThreshold_le delta 0).trans (hd6 0),?_⟩
  intro epsilon he he' q V
  have he6 : epsilon ≤ 1/6 :=
    (he'.trans (sourceMidpointThreshold_le delta 0)).trans (hd6 0)
  calc
    _ = |∑ e : Fin 4,
        (sourceMidpointNormalizedEnergy (edge e) (D e) w epsilon e (q e) (V e)-
          sourceMidpointLeadingEnergy (edge e) (D e) w e (q e) (V e))| := by
      rw [Finset.sum_sub_distrib]
    _ ≤ ∑ e : Fin 4,
        |sourceMidpointNormalizedEnergy (edge e) (D e) w epsilon e (q e) (V e)-
          sourceMidpointLeadingEnergy (edge e) (D e) w e (q e) (V e)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ e : Fin 4, epsilon*(∑ j : Fin 4, C j)*
        (sourceMidpointNormalizedEnergy (edge e) (D e) w epsilon e (q e) (V e)+
          coefficientSq (q e)) := by
      apply Finset.sum_le_sum
      intro e heU
      have hn := add_nonneg
        (sourceMidpointNormalizedEnergy_nonnegative (edge e) (D e) hw he he6 e (q e) (V e))
        (coefficientSq_nonneg (q e))
      exact (hbound e epsilon he (he'.trans (sourceMidpointThreshold_le delta e)) (q e) (V e)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hCsum e) he) hn)
    _ = _ := by rw [← Finset.mul_sum,Finset.sum_add_distrib]

theorem sourceMidpoint_four_coefficient_control (hk : 0 < k) (edge D : Fin 4 → E 2)
    (hED : ∀ e, planeCross (edge e) (D e)≠0) {w : ℝ} (hw : w ∈ Icc (0:ℝ) 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1/6 ∧
      ∀ (epsilon : ℝ), 0 ≤ epsilon → epsilon ≤ delta →
      ∀ (q : Fin 4 → totalDegreeSpace 1 k) (V : Fin 4 → RitzPk.Strip.RefinedField k),
        (∑ e : Fin 4, (coefficientSq (q e)+
          ∑ j : Fin 4, ∑ a : Exponent 2 k,
            ((polynomialEvalEquiv 2 k).symm ((V e).cell j) a)^2)) ≤
          C*((∑ e : Fin 4,
            sourceMidpointNormalizedEnergy (edge e) (D e) w epsilon e (q e) (V e))+
              ∑ e : Fin 4, coefficientSq (q e)) := by
  have hlocal (e : Fin 4) := sourceMidpointNormalizedEnergy_controls_coefficients hk
    (edge e) (D e) (hED e) hw e
  choose C hC delta hd hd6 hbound using hlocal
  have hCsum (e : Fin 4) : C e ≤ ∑ j : Fin 4, C j :=
    Finset.single_le_sum (fun j hj => le_trans zero_le_one (hC j)) (Finset.mem_univ e)
  refine ⟨∑ e : Fin 4, C e,(hC 0).trans (hCsum 0),sourceMidpointThreshold delta,
    sourceMidpointThreshold_positive delta hd,
    (sourceMidpointThreshold_le delta 0).trans (hd6 0),?_⟩
  intro epsilon he he' q V
  have he6 : epsilon ≤ 1/6 :=
    (he'.trans (sourceMidpointThreshold_le delta 0)).trans (hd6 0)
  calc
    _ ≤ ∑ e : Fin 4, (∑ j : Fin 4, C j)*
        (sourceMidpointNormalizedEnergy (edge e) (D e) w epsilon e (q e) (V e)+
          coefficientSq (q e)) := by
      apply Finset.sum_le_sum
      intro e heU
      have hn := add_nonneg
        (sourceMidpointNormalizedEnergy_nonnegative (edge e) (D e) hw he he6 e (q e) (V e))
        (coefficientSq_nonneg (q e))
      exact (hbound e epsilon he (he'.trans (sourceMidpointThreshold_le delta e)) (q e) (V e)).trans
        (mul_le_mul_of_nonneg_right (hCsum e) hn)
    _ = _ := by rw [← Finset.mul_sum,Finset.sum_add_distrib]

/-- These three identities expose the exact parameter dependence used
by the uniform physical specialization below. -/
theorem sourceMidpoint_fixed_edge (p q : Parameters) (hu : q.u=p.u) (e : Fin 4) :
    literalCollarEdge q e=literalCollarEdge p e := by
  simp only [literalCollarEdge,literalCollarStart,hu]

theorem sourceMidpoint_fixed_displacement (alpha : ℝ) (p q : Parameters)
    (hu : q.u=p.u) (heta : q.eta=p.eta) (e : Fin 4) :
    literalCollarDisplacement alpha q e=literalCollarDisplacement alpha p e := by
  simp only [literalCollarDisplacement,literalCollarStart,hu,heta]

theorem sourceMidpoint_fixed_weight (alpha : ℝ) (p q : Parameters) (heta : q.eta=p.eta) :
    RitzPk.PlanarGeometry.cutWeight alpha q.eta=RitzPk.PlanarGeometry.cutWeight alpha p.eta := by
  rw [heta]

/-- Same-u,eta uniformity is literal: after C and delta are chosen, the
entire later parameter tuple, physical model and field are arbitrary. -/
theorem sourceMidpoint_physical_uniform_error (hk : 0 < k) (hp : Positive alpha p) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1/6 ∧
      ∀ (q : Parameters), q.u=p.u → q.eta=p.eta →
      ∀ (R : PhysicalModel alpha q), q.epsilon ≤ delta →
      ∀ (U : R.geometry.Gauge R.traceGeometry k),
        |R.receiverRetainedEnergy U/q.epsilon-R.sourceMidpointLeadingTotal hk U| ≤
          q.epsilon*C*(R.receiverRetainedEnergy U/q.epsilon+
            ∑ e : Fin 4, coefficientSq (R.retainedRootTrace hk U e)) := by
  have hw := sourceCutWeight_mem hp
  obtain ⟨C,hC,delta,hd,hd6,hbound⟩ := sourceMidpoint_four_relative_error hk
    (literalCollarEdge p) (literalCollarDisplacement alpha p)
    (literalCollar_cross_nonzero hp) ⟨hw.1.le,hw.2.le⟩
  refine ⟨C,hC,delta,hd,hd6,?_⟩
  intro q hu heta R he U
  have hN : R.sourceMidpointNormalizedTotal hk U=
      ∑ e : Fin 4, sourceMidpointNormalizedEnergy (literalCollarEdge p e)
        (literalCollarDisplacement alpha p e) (RitzPk.PlanarGeometry.cutWeight alpha p.eta)
          q.epsilon e (R.retainedRootTrace hk U e) (R.sourceMidpointField hk U e) := by
    simp only [PhysicalModel.sourceMidpointNormalizedTotal,sourceMidpoint_fixed_edge p q hu,
      sourceMidpoint_fixed_displacement alpha p q hu heta,sourceMidpoint_fixed_weight alpha p q heta]
  have hL : R.sourceMidpointLeadingTotal hk U=
      ∑ e : Fin 4, sourceMidpointLeadingEnergy (literalCollarEdge p e)
        (literalCollarDisplacement alpha p e) (RitzPk.PlanarGeometry.cutWeight alpha p.eta)
          e (R.retainedRootTrace hk U e) (R.sourceMidpointField hk U e) := by
    simp only [PhysicalModel.sourceMidpointLeadingTotal,sourceMidpoint_fixed_edge p q hu,
      sourceMidpoint_fixed_displacement alpha p q hu heta,sourceMidpoint_fixed_weight alpha p q heta]
  have hret : R.receiverRetainedEnergy U/q.epsilon=R.sourceMidpointNormalizedTotal hk U := by
    rw [R.sourceMidpoint_retained_energy_exact hk (he.trans hd6) U]
    field_simp [R.positive.epsilon_pos.ne']
  simp only [hret,hN,hL]
  exact hbound q.epsilon R.positive.epsilon_pos.le he
    (R.retainedRootTrace hk U) (R.sourceMidpointField hk U)

/-- All sixteen complete midpoint deviations are controlled. Repeated
uncut owners remain two restrictions of their actual same polynomial;
the four source-cut owners remain independent. -/
theorem sourceMidpoint_physical_uniform_coefficients (hk : 0 < k) (hp : Positive alpha p) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1/6 ∧
      ∀ (q : Parameters), q.u=p.u → q.eta=p.eta →
      ∀ (R : PhysicalModel alpha q), q.epsilon ≤ delta →
      ∀ (U : R.geometry.Gauge R.traceGeometry k),
        (∑ e : Fin 4, (coefficientSq (R.retainedRootTrace hk U e)+
          ∑ j : Fin 4, ∑ a : Exponent 2 k,
            ((polynomialEvalEquiv 2 k).symm ((R.sourceMidpointField hk U e).cell j) a)^2)) ≤
          C*(R.receiverRetainedEnergy U/q.epsilon+
            ∑ e : Fin 4, coefficientSq (R.retainedRootTrace hk U e)) := by
  have hw := sourceCutWeight_mem hp
  obtain ⟨C,hC,delta,hd,hd6,hbound⟩ := sourceMidpoint_four_coefficient_control hk
    (literalCollarEdge p) (literalCollarDisplacement alpha p)
    (literalCollar_cross_nonzero hp) ⟨hw.1.le,hw.2.le⟩
  refine ⟨C,hC,delta,hd,hd6,?_⟩
  intro q hu heta R he U
  have hN : R.sourceMidpointNormalizedTotal hk U=
      ∑ e : Fin 4, sourceMidpointNormalizedEnergy (literalCollarEdge p e)
        (literalCollarDisplacement alpha p e) (RitzPk.PlanarGeometry.cutWeight alpha p.eta)
          q.epsilon e (R.retainedRootTrace hk U e) (R.sourceMidpointField hk U e) := by
    simp only [PhysicalModel.sourceMidpointNormalizedTotal,sourceMidpoint_fixed_edge p q hu,
      sourceMidpoint_fixed_displacement alpha p q hu heta,sourceMidpoint_fixed_weight alpha p q heta]
  have hret : R.receiverRetainedEnergy U/q.epsilon=R.sourceMidpointNormalizedTotal hk U := by
    rw [R.sourceMidpoint_retained_energy_exact hk (he.trans hd6) U]
    field_simp [R.positive.epsilon_pos.ne']
  simp only [hret,hN]
  exact hbound q.epsilon R.positive.epsilon_pos.le he
    (R.retainedRootTrace hk U) (R.sourceMidpointField hk U)

theorem sourceMidpoint_physical_bare_uniform_lower (hk : 0 < k) (hp : Positive alpha p) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1/6 ∧
      ∀ (q : Parameters), q.u=p.u → q.eta=p.eta →
      ∀ (R : PhysicalModel alpha q), q.epsilon ≤ delta →
      ∀ (U : R.geometry.Gauge R.traceGeometry k),
        (∑ e : Fin 4, collarMinimumEnergy hk (literalCollarEdge q e)
          (literalCollarDisplacement alpha q e) (R.retainedRootTrace hk U e)
            (R.retainedRawCentralVelocity hk U e)) ≤
          (1+q.epsilon*C)*((R.response k hk).bare U U/q.epsilon)+
            q.epsilon*C*(∑ e : Fin 4, coefficientSq (R.retainedRootTrace hk U e)) := by
  obtain ⟨C,hC,delta,hd,hd6,hbound⟩ := sourceMidpoint_physical_uniform_error hk hp
  refine ⟨C,hC,delta,hd,hd6,?_⟩
  intro q hu heta R he U
  have hsharp := R.sourceMidpoint_full_leading_lower hk U
  change _ ≤ R.sourceMidpointLeadingTotal hk U at hsharp
  have herr := (abs_le.mp (hbound q hu heta R he U)).1
  have hret : R.receiverRetainedEnergy U ≤ (R.response k hk).bare U U := by
    rw [R.bare_receiver_split hk]
    exact le_add_of_nonneg_right (matchedEnergy_self_nonneg (R.receiverRestriction k U))
  have hbare := div_le_div_of_nonneg_right hret R.positive.epsilon_pos.le
  have hscaled := mul_le_mul_of_nonneg_left hbare
    (mul_nonneg R.positive.epsilon_pos.le (le_trans zero_le_one hC))
  nlinarith

end RitzPk.Completion.Planar
