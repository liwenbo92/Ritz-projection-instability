import RitzPk.Completion.Planar.SourceMidpointLeading

/-!
# Exact positive-width Jacobian on the fixed source-midpoint pieces

These are the literal maps already identified with the source-cut frame.
Their determinant is epsilon*(1+epsilon*sT)*cross(edge,D). The actual
cutWeight bounds put sT in [-3,0], so epsilon<=1/6 keeps the tangential
factor at least 1/2, before any field is chosen. The derivative identity
uses the complete polynomial pullback and Euclidean gradient.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set MeasureTheory
open scoped BigOperators Classical

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

def sourceMidpointTangentialFactor (w epsilon : ℝ) (e j : Fin 4) : ℝ :=
  1+epsilon*sourceMidpointShearT w e j

theorem sourceMidpointShearT_bounds {w : ℝ} (hw : w ∈ Icc (0:ℝ) 1) (e j : Fin 4) :
    -3 ≤ sourceMidpointShearT w e j ∧ sourceMidpointShearT w e j ≤ 0 := by
  fin_cases e <;> fin_cases j <;>
    norm_num [sourceMidpointShearT] <;> constructor <;> linarith [hw.1,hw.2]

theorem sourceMidpointTangentialFactor_bounds {w epsilon : ℝ}
    (hw : w ∈ Icc (0:ℝ) 1) (he : 0 ≤ epsilon) (he' : epsilon ≤ 1/6) (e j : Fin 4) :
    (1/2:ℝ) ≤ sourceMidpointTangentialFactor w epsilon e j ∧
      sourceMidpointTangentialFactor w epsilon e j ≤ 1 ∧
      1-3*epsilon ≤ sourceMidpointTangentialFactor w epsilon e j := by
  have h := sourceMidpointShearT_bounds hw e j
  have hl := mul_le_mul_of_nonneg_left h.1 he
  have hu := mul_le_mul_of_nonneg_left h.2 he
  unfold sourceMidpointTangentialFactor
  exact ⟨by nlinarith,by nlinarith,by nlinarith⟩

def sourceMidpointColumnT (alpha : ℝ) (p : Parameters) (e j : Fin 4) : E 2 :=
  sourceMidpointTangentialFactor (RitzPk.PlanarGeometry.cutWeight alpha p.eta) p.epsilon e j •
    literalCollarEdge p e

def sourceMidpointColumnR (alpha : ℝ) (p : Parameters) (e j : Fin 4) : E 2 :=
  p.epsilon • (literalCollarDisplacement alpha p e+
    sourceMidpointShearR (RitzPk.PlanarGeometry.cutWeight alpha p.eta) e j • literalCollarEdge p e)

def sourceMidpointLinear (alpha : ℝ) (p : Parameters) (e j : Fin 4) : E 2 →ₗ[ℝ] E 2 :=
  planeColumns (sourceMidpointColumnT alpha p e j) (sourceMidpointColumnR alpha p e j)

theorem sourceMidpointColumns_cross (alpha : ℝ) (p : Parameters) (e j : Fin 4) :
    planeCross (sourceMidpointColumnT alpha p e j) (sourceMidpointColumnR alpha p e j)=
      p.epsilon*sourceMidpointTangentialFactor (RitzPk.PlanarGeometry.cutWeight alpha p.eta)
        p.epsilon e j*planeCross (literalCollarEdge p e) (literalCollarDisplacement alpha p e) := by
  simp only [sourceMidpointColumnT,sourceMidpointColumnR,planeCross,
    PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  ring

theorem sourceMidpointColumns_nonzero (hp : Positive alpha p) (he : p.epsilon ≤ 1/6)
    (e j : Fin 4) :
    planeCross (sourceMidpointColumnT alpha p e j) (sourceMidpointColumnR alpha p e j)≠0 := by
  have hw := sourceCutWeight_mem hp
  have hs := (sourceMidpointTangentialFactor_bounds ⟨hw.1.le,hw.2.le⟩ hp.epsilon_pos.le he e j).1
  rw [sourceMidpointColumns_cross]
  exact mul_ne_zero (mul_ne_zero hp.epsilon_pos.ne' (by linarith)) (literalCollar_cross_nonzero hp e)

theorem sourceMidpointLinear_det (alpha : ℝ) (p : Parameters) (e j : Fin 4) :
    LinearMap.det (sourceMidpointLinear alpha p e j)=
      p.epsilon*sourceMidpointTangentialFactor (RitzPk.PlanarGeometry.cutWeight alpha p.eta)
        p.epsilon e j*planeCross (literalCollarEdge p e) (literalCollarDisplacement alpha p e) := by
  rw [sourceMidpointLinear,planeColumns_det,sourceMidpointColumns_cross]

theorem sourceMidpointMap_hasFDerivAt (alpha : ℝ) (p : Parameters) (e j : Fin 4) (x : E 2) :
    HasFDerivAt (sourceMidpointMap alpha p e j)
      (sourceMidpointLinear alpha p e j).toContinuousLinearMap x :=
  (sourceMidpointLinear alpha p e j).toContinuousLinearMap.hasFDerivAt.const_add _

theorem sourceMidpointMap_injective (hp : Positive alpha p) (he : p.epsilon ≤ 1/6) (e j : Fin 4) :
    Function.Injective (sourceMidpointMap alpha p e j) := by
  intro x y hxy
  apply planeColumns_injective _ _ (sourceMidpointColumns_nonzero hp he e j)
  change _+sourceMidpointLinear alpha p e j x=_+sourceMidpointLinear alpha p e j y at hxy
  exact add_left_cancel hxy

theorem sourceMidpointMap_integral_image (hp : Positive alpha p) (he : p.epsilon ≤ 1/6)
    (e j : Fin 4) {S : Set (E 2)} (hS : MeasurableSet S) (f : E 2 → ℝ) :
    (∫ x in sourceMidpointMap alpha p e j '' S, f x)=
      |LinearMap.det (sourceMidpointLinear alpha p e j)| *
        ∫ x in S, f (sourceMidpointMap alpha p e j x) := by
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume hS
    (fun x _ => (sourceMidpointMap_hasFDerivAt alpha p e j x).hasFDerivWithinAt)
    (sourceMidpointMap_injective hp he e j).injOn f
  simpa only [smul_eq_mul,integral_const_mul] using! h

def sourceMidpointPolynomialPullback (alpha : ℝ) (p : Parameters) (e j : Fin 4)
    (q : totalDegreeSpace 2 k) : totalDegreeSpace 2 k :=
  ⟨fun x => q.val (sourceMidpointMap alpha p e j x),
    totalDegree_comp_affine q.property (sourceMidpointMap alpha p e j)⟩

theorem sourceMidpointPolynomialPullback_fderiv (alpha : ℝ) (p : Parameters) (e j : Fin 4)
    (q : totalDegreeSpace 2 k) (x : E 2) :
    fderiv ℝ (sourceMidpointPolynomialPullback alpha p e j q).val x=
      (fderiv ℝ q.val (sourceMidpointMap alpha p e j x)).comp
        (sourceMidpointLinear alpha p e j).toContinuousLinearMap := by
  have hq := ((totalDegree_contDiff q.property).differentiable (by simp)
    (sourceMidpointMap alpha p e j x)).hasFDerivAt
  exact (hq.comp x (sourceMidpointMap_hasFDerivAt alpha p e j x)).fderiv

theorem sourceMidpointPolynomialPullback_derivativeT (alpha : ℝ) (p : Parameters) (e j : Fin 4)
    (q : totalDegreeSpace 2 k) (x : E 2) :
    stripDerivativeT (sourceMidpointPolynomialPullback alpha p e j q).val x=
      (sourceMidpointColumnT alpha p e j) 0*stripDerivativeT q.val (sourceMidpointMap alpha p e j x)+
        (sourceMidpointColumnT alpha p e j) 1*stripDerivativeR q.val (sourceMidpointMap alpha p e j x) := by
  unfold stripDerivativeT directional
  rw [sourceMidpointPolynomialPullback_fderiv]
  change fderiv ℝ q.val (sourceMidpointMap alpha p e j x)
    (sourceMidpointLinear alpha p e j stripDirectionT)=_
  have hc : sourceMidpointLinear alpha p e j stripDirectionT=sourceMidpointColumnT alpha p e j := by
    simp [sourceMidpointLinear,planeColumns,stripDirectionT,stripPoint]
  rw [hc,← stripPoint_coordinates (sourceMidpointColumnT alpha p e j),plane_fderiv_apply]
  rfl

theorem sourceMidpointPolynomialPullback_derivativeR (alpha : ℝ) (p : Parameters) (e j : Fin 4)
    (q : totalDegreeSpace 2 k) (x : E 2) :
    stripDerivativeR (sourceMidpointPolynomialPullback alpha p e j q).val x=
      (sourceMidpointColumnR alpha p e j) 0*stripDerivativeT q.val (sourceMidpointMap alpha p e j x)+
        (sourceMidpointColumnR alpha p e j) 1*stripDerivativeR q.val (sourceMidpointMap alpha p e j x) := by
  unfold stripDerivativeR directional
  rw [sourceMidpointPolynomialPullback_fderiv]
  change fderiv ℝ q.val (sourceMidpointMap alpha p e j x)
    (sourceMidpointLinear alpha p e j stripDirectionR)=_
  have hc : sourceMidpointLinear alpha p e j stripDirectionR=sourceMidpointColumnR alpha p e j := by
    simp [sourceMidpointLinear,planeColumns,stripDirectionR,stripPoint]
  rw [hc,← stripPoint_coordinates (sourceMidpointColumnR alpha p e j),plane_fderiv_apply]
  rfl

def sourceMidpointCofactorDensity (alpha : ℝ) (p : Parameters) (e j : Fin 4)
    (q : totalDegreeSpace 2 k) (x : E 2) : ℝ :=
  let T := sourceMidpointColumnT alpha p e j
  let N := sourceMidpointColumnR alpha p e j
  ((N 1*stripDerivativeT q.val x-T 1*stripDerivativeR q.val x)/planeCross T N)^2+
    ((T 0*stripDerivativeR q.val x-N 0*stripDerivativeT q.val x)/planeCross T N)^2

private theorem inverse_columns_energy (T N : E 2) (hn : planeCross T N ≠ 0) (u v : ℝ) :
    u*u+v*v=
      ((N 1*(T 0*u+T 1*v)-T 1*(N 0*u+N 1*v))/planeCross T N)^2+
      ((T 0*(N 0*u+N 1*v)-N 0*(T 0*u+T 1*v))/planeCross T N)^2 := by
  have hu : (N 1*(T 0*u+T 1*v)-T 1*(N 0*u+N 1*v))/planeCross T N=u := by
    rw [div_eq_iff hn,planeCross]
    ring
  have hv : (T 0*(N 0*u+N 1*v)-N 0*(T 0*u+T 1*v))/planeCross T N=v := by
    rw [div_eq_iff hn,planeCross]
    ring
  rw [hu,hv,pow_two,pow_two]

theorem sourceMidpointPullback_energy_density (hp : Positive alpha p) (he : p.epsilon ≤ 1/6)
    (e j : Fin 4) (q : totalDegreeSpace 2 k) (x : E 2) :
    ‖gradient q.val (sourceMidpointMap alpha p e j x)‖^2=
      sourceMidpointCofactorDensity alpha p e j (sourceMidpointPolynomialPullback alpha p e j q) x := by
  rw [← real_inner_self_eq_norm_sq,plane_inner,plane_gradient_zero,plane_gradient_one]
  unfold sourceMidpointCofactorDensity
  rw [sourceMidpointPolynomialPullback_derivativeT,sourceMidpointPolynomialPullback_derivativeR]
  exact inverse_columns_energy _ _ (sourceMidpointColumns_nonzero hp he e j) _ _

/-- Original Euclidean energy on each actual mapped midpoint piece. -/
theorem sourceMidpointPolynomial_energy (hp : Positive alpha p) (he : p.epsilon ≤ 1/6)
    (e j : Fin 4) (q : totalDegreeSpace 2 k) :
    (∫ y in sourceMidpointMap alpha p e j '' RitzPk.Strip.shortCell j, ‖gradient q.val y‖^2)=
      |LinearMap.det (sourceMidpointLinear alpha p e j)| *
        ∫ x in RitzPk.Strip.shortCell j,
          sourceMidpointCofactorDensity alpha p e j (sourceMidpointPolynomialPullback alpha p e j q) x := by
  rw [sourceMidpointMap_integral_image hp he e j (RitzPk.Strip.shortCell_compact j).measurableSet]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (sourceMidpointPullback_energy_density hp he e j q)

end RitzPk.Completion.Planar
