import RitzPk.Completion.Planar.SourceMidpointJacobian

/-!
# Finite-width cofactor expansion on the fixed midpoint cells

Each normalized physical density has the exact quadratic numerator
`|L+epsilon*E|²` and denominator `(1+epsilon*sT)*abs(cross)`.
The explicit bounds sT in [-3,0] and epsilon<=1/6 yield a two-sided
error with the full derivative remainder `(8|L|²+4|E|²)/abs(cross)`.

The physical-cell theorem constructs its representation from every
original gauge polynomial. No analytic expansion, minimizing property
or desired energy estimate is supplied as an input. The error remains
field-dependent until full fixed-space coercivity is applied.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set MeasureTheory
open scoped BigOperators Classical

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

def sourceMidpointLeadingCofactor (edge D : E 2) (w : ℝ) (e j : Fin 4)
    (q : totalDegreeSpace 1 k) (V : RitzPk.Strip.RefinedField k) (x : E 2) : Fin 2 → ℝ :=
  ![(D 1+sourceMidpointShearR w e j*edge 1)*lineValue (lineDerivative q) (x 0)-
      edge 1*stripDerivativeR (V.cell j).val x,
    edge 0*stripDerivativeR (V.cell j).val x-
      (D 0+sourceMidpointShearR w e j*edge 0)*lineValue (lineDerivative q) (x 0)]

def sourceMidpointErrorCofactor (edge D : E 2) (w : ℝ) (e j : Fin 4)
    (V : RitzPk.Strip.RefinedField k) (x : E 2) : Fin 2 → ℝ :=
  ![(D 1+sourceMidpointShearR w e j*edge 1)*stripDerivativeT (V.cell j).val x-
      sourceMidpointShearT w e j*edge 1*stripDerivativeR (V.cell j).val x,
    sourceMidpointShearT w e j*edge 0*stripDerivativeR (V.cell j).val x-
      (D 0+sourceMidpointShearR w e j*edge 0)*stripDerivativeT (V.cell j).val x]

def sourceMidpointErrorDensity (edge D : E 2) (w : ℝ) (e j : Fin 4)
    (q : totalDegreeSpace 1 k) (V : RitzPk.Strip.RefinedField k) (x : E 2) : ℝ :=
  (8*((sourceMidpointLeadingCofactor edge D w e j q V x 0)^2+
      (sourceMidpointLeadingCofactor edge D w e j q V x 1)^2)+
    4*((sourceMidpointErrorCofactor edge D w e j V x 0)^2+
      (sourceMidpointErrorCofactor edge D w e j V x 1)^2))/|planeCross edge D|

def sourceMidpointNormalizedDensity (edge D : E 2) (w epsilon : ℝ) (e j : Fin 4)
    (q : totalDegreeSpace 1 k) (V : RitzPk.Strip.RefinedField k) (x : E 2) : ℝ :=
  (((sourceMidpointLeadingCofactor edge D w e j q V x 0)+
      epsilon*(sourceMidpointErrorCofactor edge D w e j V x 0))^2+
    ((sourceMidpointLeadingCofactor edge D w e j q V x 1)+
      epsilon*(sourceMidpointErrorCofactor edge D w e j V x 1))^2)/
    (sourceMidpointTangentialFactor w epsilon e j*|planeCross edge D|)

theorem two_squares_source_midpoint_bound (a b c d epsilon theta : ℝ)
    (he : 0 ≤ epsilon) (he' : epsilon ≤ 1/6)
    (htheta : (1/2:ℝ) ≤ theta ∧ theta ≤ 1 ∧ 1-3*epsilon ≤ theta) :
    (a^2+c^2)-epsilon*(8*(a^2+c^2)+4*(b^2+d^2)) ≤
        ((a+epsilon*b)^2+(c+epsilon*d)^2)/theta ∧
      ((a+epsilon*b)^2+(c+epsilon*d)^2)/theta ≤
        (a^2+c^2)+epsilon*(8*(a^2+c^2)+4*(b^2+d^2)) := by
  have ht : 0 < theta := by linarith [htheta.1]
  have hA : 0 ≤ a^2+c^2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hB : 0 ≤ b^2+d^2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hN : 0 ≤ (a+epsilon*b)^2+(c+epsilon*d)^2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  constructor
  · have hsum := mul_nonneg he (add_nonneg (sq_nonneg (a+b)) (sq_nonneg (c+d)))
    have hquad := mul_nonneg (sq_nonneg epsilon) hB
    have hl : (a^2+c^2)-epsilon*((a^2+c^2)+(b^2+d^2)) ≤
        (a+epsilon*b)^2+(c+epsilon*d)^2 := by nlinarith
    have hr := mul_nonneg he (show 0 ≤ 7*(a^2+c^2)+3*(b^2+d^2) by positivity)
    have hfirst : (a^2+c^2)-epsilon*(8*(a^2+c^2)+4*(b^2+d^2)) ≤
        (a+epsilon*b)^2+(c+epsilon*d)^2 := by nlinarith
    apply hfirst.trans
    apply (le_div_iff₀ ht).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr htheta.2.1) hN]
  · apply (div_le_iff₀ ht).mpr
    have hu := two_squares_perturbation a b c d epsilon he
    have hbase := mul_nonneg (sub_nonneg.mpr htheta.2.2) hA
    have hremain := mul_nonneg
      (mul_nonneg he (sub_nonneg.mpr htheta.1))
      (show 0 ≤ 8*(a^2+c^2)+4*(b^2+d^2) by positivity)
    have hBpay := mul_nonneg (mul_nonneg he (show 0 ≤ 1-epsilon by linarith)) hB
    nlinarith

theorem sourceMidpointDensity_bounds (edge D : E 2) {w epsilon : ℝ}
    (hw : w ∈ Icc (0:ℝ) 1) (he : 0 ≤ epsilon) (he' : epsilon ≤ 1/6)
    (e j : Fin 4) (q : totalDegreeSpace 1 k) (V : RitzPk.Strip.RefinedField k) (x : E 2) :
    sourceMidpointLeadingDensity edge D w e j q V x-
        epsilon*sourceMidpointErrorDensity edge D w e j q V x ≤
      sourceMidpointNormalizedDensity edge D w epsilon e j q V x ∧
    sourceMidpointNormalizedDensity edge D w epsilon e j q V x ≤
      sourceMidpointLeadingDensity edge D w e j q V x+
        epsilon*sourceMidpointErrorDensity edge D w e j q V x := by
  obtain ⟨hl,hu⟩ := two_squares_source_midpoint_bound
    (sourceMidpointLeadingCofactor edge D w e j q V x 0)
    (sourceMidpointErrorCofactor edge D w e j V x 0)
    (sourceMidpointLeadingCofactor edge D w e j q V x 1)
    (sourceMidpointErrorCofactor edge D w e j V x 1) epsilon
    (sourceMidpointTangentialFactor w epsilon e j) he he'
    (sourceMidpointTangentialFactor_bounds hw he he' e j)
  constructor
  · simpa only [div_div,sub_div,mul_div_assoc,sourceMidpointNormalizedDensity,
      sourceMidpointErrorDensity,sourceMidpointLeadingCofactor,sourceMidpointLeadingDensity] using!
      div_le_div_of_nonneg_right hl (abs_nonneg (planeCross edge D))
  · simpa only [div_div,add_div,mul_div_assoc,sourceMidpointNormalizedDensity,
      sourceMidpointErrorDensity,sourceMidpointLeadingCofactor,sourceMidpointLeadingDensity] using!
      div_le_div_of_nonneg_right hu (abs_nonneg (planeCross edge D))

theorem sourceMidpointLeadingCofactor_continuous (edge D : E 2) (w : ℝ)
    (e j : Fin 4) (a : Fin 2) (q : totalDegreeSpace 1 k)
    (V : RitzPk.Strip.RefinedField k) :
    Continuous (fun x => sourceMidpointLeadingCofactor edge D w e j q V x a) := by
  have hp := (lineValue_continuous (lineDerivative q)).comp
    (coordinate_contDiff 2 0).continuous
  have hr := stripDerivativeR_continuous (V.cell j)
  fin_cases a
  · exact (hp.const_mul _).sub (hr.const_mul _)
  · exact (hr.const_mul _).sub (hp.const_mul _)

theorem sourceMidpointErrorCofactor_continuous (edge D : E 2) (w : ℝ)
    (e j : Fin 4) (a : Fin 2) (V : RitzPk.Strip.RefinedField k) :
    Continuous (fun x => sourceMidpointErrorCofactor edge D w e j V x a) := by
  have ht := stripDerivativeT_continuous (V.cell j)
  have hr := stripDerivativeR_continuous (V.cell j)
  fin_cases a
  · exact (ht.const_mul _).sub (hr.const_mul _)
  · exact (hr.const_mul _).sub (ht.const_mul _)

theorem sourceMidpointLeadingDensity_continuous (edge D : E 2) (w : ℝ)
    (e j : Fin 4) (q : totalDegreeSpace 1 k) (V : RitzPk.Strip.RefinedField k) :
    Continuous (sourceMidpointLeadingDensity edge D w e j q V) :=
  (((sourceMidpointLeadingCofactor_continuous edge D w e j 0 q V).pow 2).add
    ((sourceMidpointLeadingCofactor_continuous edge D w e j 1 q V).pow 2)).div_const _

theorem sourceMidpointErrorDensity_continuous (edge D : E 2) (w : ℝ)
    (e j : Fin 4) (q : totalDegreeSpace 1 k) (V : RitzPk.Strip.RefinedField k) :
    Continuous (sourceMidpointErrorDensity edge D w e j q V) := by
  have h0 := sourceMidpointLeadingCofactor_continuous edge D w e j 0 q V
  have h1 := sourceMidpointLeadingCofactor_continuous edge D w e j 1 q V
  have h2 := sourceMidpointErrorCofactor_continuous edge D w e j 0 V
  have h3 := sourceMidpointErrorCofactor_continuous edge D w e j 1 V
  exact ((((h0.pow 2).add (h1.pow 2)).const_mul 8).add
    (((h2.pow 2).add (h3.pow 2)).const_mul 4)).div_const _

theorem sourceMidpointNormalizedDensity_continuous (edge D : E 2) (w epsilon : ℝ)
    (e j : Fin 4) (q : totalDegreeSpace 1 k) (V : RitzPk.Strip.RefinedField k) :
    Continuous (sourceMidpointNormalizedDensity edge D w epsilon e j q V) := by
  have h0 := sourceMidpointLeadingCofactor_continuous edge D w e j 0 q V
  have h1 := sourceMidpointLeadingCofactor_continuous edge D w e j 1 q V
  have h2 := sourceMidpointErrorCofactor_continuous edge D w e j 0 V
  have h3 := sourceMidpointErrorCofactor_continuous edge D w e j 1 V
  exact (((h0.add (h2.const_mul epsilon)).pow 2).add
    ((h1.add (h3.const_mul epsilon)).pow 2)).div_const _

def sourceMidpointErrorEnergy (edge D : E 2) (w : ℝ) (e : Fin 4)
    (q : totalDegreeSpace 1 k) (V : RitzPk.Strip.RefinedField k) : ℝ :=
  ∑ j : Fin 4, ∫ x in RitzPk.Strip.shortCell j,
    sourceMidpointErrorDensity edge D w e j q V x

def sourceMidpointNormalizedEnergy (edge D : E 2) (w epsilon : ℝ) (e : Fin 4)
    (q : totalDegreeSpace 1 k) (V : RitzPk.Strip.RefinedField k) : ℝ :=
  ∑ j : Fin 4, ∫ x in RitzPk.Strip.shortCell j,
    sourceMidpointNormalizedDensity edge D w epsilon e j q V x

theorem sourceMidpointLeadingEnergy_nonnegative (edge D : E 2) (w : ℝ) (e : Fin 4)
    (q : totalDegreeSpace 1 k) (V : RitzPk.Strip.RefinedField k) :
    0 ≤ sourceMidpointLeadingEnergy edge D w e q V := by
  apply Finset.sum_nonneg
  intro j hj
  exact integral_nonneg (fun x => div_nonneg
    (add_nonneg (sq_nonneg _) (sq_nonneg _)) (abs_nonneg _))

theorem sourceMidpointErrorEnergy_nonnegative (edge D : E 2) (w : ℝ) (e : Fin 4)
    (q : totalDegreeSpace 1 k) (V : RitzPk.Strip.RefinedField k) :
    0 ≤ sourceMidpointErrorEnergy edge D w e q V := by
  apply Finset.sum_nonneg
  intro j hj
  apply integral_nonneg
  intro x
  dsimp [sourceMidpointErrorDensity]
  positivity

/-- A two-sided bound on the fixed four-cell space. Its remainder keeps
the full field derivatives, so this statement alone is not a uniform
estimate for fields which change with epsilon. -/
theorem sourceMidpointNormalizedEnergy_bounds (edge D : E 2) {w epsilon : ℝ}
    (hw : w ∈ Icc (0:ℝ) 1) (he : 0 ≤ epsilon) (he' : epsilon ≤ 1/6)
    (e : Fin 4) (q : totalDegreeSpace 1 k) (V : RitzPk.Strip.RefinedField k) :
    sourceMidpointLeadingEnergy edge D w e q V-
        epsilon*sourceMidpointErrorEnergy edge D w e q V ≤
      sourceMidpointNormalizedEnergy edge D w epsilon e q V ∧
    sourceMidpointNormalizedEnergy edge D w epsilon e q V ≤
      sourceMidpointLeadingEnergy edge D w e q V+
        epsilon*sourceMidpointErrorEnergy edge D w e q V := by
  have hL (j : Fin 4) := (sourceMidpointLeadingDensity_continuous edge D w e j q V).continuousOn.integrableOn_compact
    (μ := volume) (RitzPk.Strip.shortCell_compact j)
  have hR (j : Fin 4) := (sourceMidpointErrorDensity_continuous edge D w e j q V).continuousOn.integrableOn_compact
    (μ := volume) (RitzPk.Strip.shortCell_compact j)
  have hN (j : Fin 4) := (sourceMidpointNormalizedDensity_continuous edge D w epsilon e j q V).continuousOn.integrableOn_compact
    (μ := volume) (RitzPk.Strip.shortCell_compact j)
  constructor
  · unfold sourceMidpointLeadingEnergy sourceMidpointErrorEnergy sourceMidpointNormalizedEnergy
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro j hj
    rw [← integral_const_mul,← integral_sub (hL j) ((hR j).const_mul epsilon)]
    exact integral_mono ((hL j).sub ((hR j).const_mul epsilon)) (hN j)
      (fun x => (sourceMidpointDensity_bounds edge D hw he he' e j q V x).1)
  · unfold sourceMidpointLeadingEnergy sourceMidpointErrorEnergy sourceMidpointNormalizedEnergy
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j hj
    rw [← integral_const_mul,← integral_add (hL j) ((hR j).const_mul epsilon)]
    exact integral_mono (hN j) ((hL j).add ((hR j).const_mul epsilon))
      (fun x => (sourceMidpointDensity_bounds edge D hw he he' e j q V x).2)

theorem sourceMidpointNormalizedEnergy_error (edge D : E 2) {w epsilon : ℝ}
    (hw : w ∈ Icc (0:ℝ) 1) (he : 0 ≤ epsilon) (he' : epsilon ≤ 1/6)
    (e : Fin 4) (q : totalDegreeSpace 1 k) (V : RitzPk.Strip.RefinedField k) :
    |sourceMidpointNormalizedEnergy edge D w epsilon e q V-
      sourceMidpointLeadingEnergy edge D w e q V| ≤
        epsilon*sourceMidpointErrorEnergy edge D w e q V := by
  obtain ⟨hl,hu⟩ := sourceMidpointNormalizedEnergy_bounds edge D hw he he' e q V
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def sourceMidpointTrial (epsilon : ℝ) (q : totalDegreeSpace 1 k)
    (V : RitzPk.Strip.RefinedField k) (j : Fin 4) : totalDegreeSpace 2 k :=
  (materialStripBase q).val 0+epsilon • V.cell j

theorem sourceMidpointTrial_derivativeT (epsilon : ℝ) (q : totalDegreeSpace 1 k)
    (V : RitzPk.Strip.RefinedField k) (j : Fin 4) (x : E 2) :
    stripDerivativeT (sourceMidpointTrial epsilon q V j).val x=
      lineValue (lineDerivative q) (x 0)+epsilon*stripDerivativeT (V.cell j).val x :=
  stripDerivativeT_trial q (onePolynomialStrip (V.cell j)) epsilon 0 x

theorem sourceMidpointTrial_derivativeR (epsilon : ℝ) (q : totalDegreeSpace 1 k)
    (V : RitzPk.Strip.RefinedField k) (j : Fin 4) (x : E 2) :
    stripDerivativeR (sourceMidpointTrial epsilon q V j).val x=
      epsilon*stripDerivativeR (V.cell j).val x :=
  stripDerivativeR_trial q (onePolynomialStrip (V.cell j)) epsilon 0 x

theorem sourceMidpointTrial_density_exact (hp : Positive alpha p) (he : p.epsilon ≤ 1/6)
    (e j : Fin 4) (q : totalDegreeSpace 1 k) (V : RitzPk.Strip.RefinedField k) (x : E 2) :
    |LinearMap.det (sourceMidpointLinear alpha p e j)| *
      sourceMidpointCofactorDensity alpha p e j (sourceMidpointTrial p.epsilon q V j) x=
      p.epsilon*sourceMidpointNormalizedDensity (literalCollarEdge p e)
        (literalCollarDisplacement alpha p e) (RitzPk.PlanarGeometry.cutWeight alpha p.eta)
          p.epsilon e j q V x := by
  let w := RitzPk.PlanarGeometry.cutWeight alpha p.eta
  let edge := literalCollarEdge p e
  let D := literalCollarDisplacement alpha p e
  have hnum0 : (sourceMidpointColumnR alpha p e j) 1*
      stripDerivativeT (sourceMidpointTrial p.epsilon q V j).val x-
      (sourceMidpointColumnT alpha p e j) 1*
        stripDerivativeR (sourceMidpointTrial p.epsilon q V j).val x=
      p.epsilon*(sourceMidpointLeadingCofactor edge D w e j q V x 0+
        p.epsilon*sourceMidpointErrorCofactor edge D w e j V x 0) := by
    rw [sourceMidpointTrial_derivativeT,sourceMidpointTrial_derivativeR]
    simp [sourceMidpointColumnR,sourceMidpointColumnT,sourceMidpointTangentialFactor,
      sourceMidpointLeadingCofactor,sourceMidpointErrorCofactor,w,edge,D,
      PiLp.add_apply,PiLp.smul_apply] <;> ring
  have hnum1 : (sourceMidpointColumnT alpha p e j) 0*
      stripDerivativeR (sourceMidpointTrial p.epsilon q V j).val x-
      (sourceMidpointColumnR alpha p e j) 0*
        stripDerivativeT (sourceMidpointTrial p.epsilon q V j).val x=
      p.epsilon*(sourceMidpointLeadingCofactor edge D w e j q V x 1+
        p.epsilon*sourceMidpointErrorCofactor edge D w e j V x 1) := by
    rw [sourceMidpointTrial_derivativeT,sourceMidpointTrial_derivativeR]
    simp [sourceMidpointColumnR,sourceMidpointColumnT,sourceMidpointTangentialFactor,
      sourceMidpointLeadingCofactor,sourceMidpointErrorCofactor,w,edge,D,
      PiLp.add_apply,PiLp.smul_apply] <;> ring
  have hw := sourceCutWeight_mem hp
  have ht := (sourceMidpointTangentialFactor_bounds ⟨hw.1.le,hw.2.le⟩ hp.epsilon_pos.le he e j).1
  dsimp only [sourceMidpointCofactorDensity]
  rw [sourceMidpointLinear_det,hnum0,hnum1,sourceMidpointColumns_cross]
  exact scaled_cofactor_identity hp.epsilon_pos (by linarith)
    (literalCollar_cross_nonzero hp e) _ _

namespace PhysicalModel
variable (R : PhysicalModel alpha p) (hk : 0 < k)

/-- Exact reconstruction of the entire polynomial pulled back from its
original owner, not just its values on the triangle. -/
theorem sourceMidpointField_reconstruct (U : R.geometry.Gauge R.traceGeometry k) (e j : Fin 4) :
    sourceMidpointTrial p.epsilon (R.retainedRootTrace hk U e) (R.sourceMidpointField hk U e) j=
      sourceMidpointPolynomialPullback alpha p e j
        (U.val.val (R.frameIndex (retainedFrameIndex (sourceMidpointOwner e j)))) := by
  apply Subtype.ext
  funext x
  change (R.retainedRootTrace hk U e).val (horizontalLinear x)+
    p.epsilon*(p.epsilon⁻¹*((R.sourceMidpointPolynomial U e j).val x-
      (R.retainedRootTrace hk U e).val (horizontalLinear x)))=_
  rw [← mul_assoc,mul_inv_cancel₀ R.positive.epsilon_pos.ne',one_mul]
  change _=(R.sourceMidpointPolynomial U e j).val x
  ring

/-- The finite physical energy of each fixed midpoint piece, with every
original polynomial coefficient and the genuine Euclidean norm. -/
theorem sourceMidpoint_cell_energy_exact (he : p.epsilon ≤ 1/6)
    (U : R.geometry.Gauge R.traceGeometry k) (e j : Fin 4) :
    (∫ y in sourceMidpointMap alpha p e j '' RitzPk.Strip.shortCell j,
      ‖gradient (U.val.val (R.frameIndex (retainedFrameIndex (sourceMidpointOwner e j)))).val y‖^2)=
      p.epsilon*(∫ x in RitzPk.Strip.shortCell j,
        sourceMidpointNormalizedDensity (literalCollarEdge p e) (literalCollarDisplacement alpha p e)
          (RitzPk.PlanarGeometry.cutWeight alpha p.eta) p.epsilon e j
          (R.retainedRootTrace hk U e) (R.sourceMidpointField hk U e) x) := by
  rw [sourceMidpointPolynomial_energy R.positive he,
    ← R.sourceMidpointField_reconstruct hk U e j,← integral_const_mul]
  have hd := funext (sourceMidpointTrial_density_exact R.positive he e j
    (R.retainedRootTrace hk U e) (R.sourceMidpointField hk U e))
  rw [hd,integral_const_mul]

end PhysicalModel
end RitzPk.Completion.Planar
