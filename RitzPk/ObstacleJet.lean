import RitzPk.LocalInverseUniform
import RitzPk.Analysis.PkRitz

/-! Uniform value and first derivative estimates for physical polynomials.
The directional derivative is in the original degree space by pointwise
closure of that finite-dimensional space under difference quotients. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Obstacle.Inverse
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Filter Metric
open scoped Classical Topology RealInnerProductSpace

variable {d k : ℕ}

theorem smooth (c : Coefficients d k) : Differentiable ℝ (evalPolynomial c) :=
  (evalPolynomial_contDiff c).differentiable (by simp)

theorem directional {f : E d → ℝ} (hf : f ∈ totalDegreeSpace d k) (v : E d) :
    (fun x => fderiv ℝ f x v) ∈ totalDegreeSpace d k := by
  obtain ⟨c,rfl⟩ := (mem_totalDegreeSpace_iff _).mp hf
  letI := totalDegreeSpace_finiteDimensional d k
  let q := fun (t : ℝ) (x : E d) =>
    t⁻¹ • (evalPolynomial c (t • v + x) - evalPolynomial c x)
  apply (totalDegreeSpace d k).closed_of_finiteDimensional.mem_of_tendsto
    (f:=q) (b:=𝓝[≠] (0:ℝ))
  · apply tendsto_pi_nhds.mpr
    intro x
    have ht : HasDerivAt (fun t : ℝ => t • v + x) v 0 := by
      simpa using (((hasDerivAt_id (0:ℝ)).smul_const v).add_const x)
    have hu := ((smooth c _).hasFDerivAt.comp_hasDerivAt 0 ht).tendsto_slope_zero
    simpa [q,Function.comp_def] using hu
  · exact Eventually.of_forall fun t => (totalDegreeSpace d k).smul_mem _
      ((totalDegreeSpace d k).sub_mem (totalDegree_comp_affine
        (show evalPolynomial c ∈ totalDegreeSpace d k from ⟨c,rfl⟩)
        (AffineEquiv.constVAdd ℝ (E d) (t • v)).toAffineMap) ⟨c,rfl⟩)

def diffOn (k : ℕ) (A : Set (E d)) :
    Coefficients d k →ₗ[ℝ] C(↥A, E d →L[ℝ] ℝ) where
  toFun c := ⟨fun y => fderiv ℝ (evalPolynomial c) y.val,
    ((evalPolynomial_contDiff c).continuous_fderiv (by simp)).comp continuous_subtype_val⟩
  map_add' c b := by
    apply ContinuousMap.ext
    intro y
    change fderiv ℝ (evalPolynomial (c+b)) y.val = _
    rw [show evalPolynomial (c+b) = evalPolynomial c + evalPolynomial b from
      (polynomialEvalLinear d k).map_add c b,fderiv_add (smooth c _) (smooth b _)]
    rfl
  map_smul' a c := by
    apply ContinuousMap.ext
    intro y
    change fderiv ℝ (evalPolynomial (a • c)) y.val = _
    rw [show evalPolynomial (a • c) = a • evalPolynomial c from
      (polynomialEvalLinear d k).map_smul a c,fderiv_const_smul (smooth c _)]
    rfl

theorem linear_bound {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ X] (D : X →ₗ[ℝ] Y) :
    ∃ C : ℝ, ∀ x, ‖D x‖ ≤ C*‖x‖ :=
  ⟨‖D.toContinuousLinearMap‖,fun x => D.toContinuousLinearMap.le_opNorm x⟩

theorem compact_jet (k : ℕ) (A S : Set (E d)) (hA : IsCompact A) (hS : IsCompact S)
    (hne : (interior S).Nonempty) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : Coefficients d k) (y : E d), y ∈ A →
      (evalPolynomial c y) ^ 2 + ‖fderiv ℝ (evalPolynomial c) y‖ ^ 2 ≤
        C * ∫ z in S, (evalPolynomial c z) ^ 2 := by
  letI : CompactSpace (↥A) := isCompact_iff_compactSpace.mp hA
  letI := cellPolynomialSpace_finiteDimensional k S hS.measurableSet hS.isBounded
  let e := cellPolynomialEquiv (k := k) S hS.measurableSet hS.isBounded hne
  let D := ((diffOn k A).comp e.symm.toLinearMap)
  obtain ⟨B,hB⟩ := linear_bound (X:=↥(cellPolynomialSpace k S hS.measurableSet hS.isBounded)) (Y:=C(↥A,E d →L[ℝ] ℝ)) D
  obtain ⟨C,hC,hv⟩ := LocalInverse.compact_estimate k A S hA hS hne
  refine ⟨C+B^2,by positivity,?_⟩
  intro c y hy
  have hb := ((D (e c)).norm_coe_le_norm ⟨y, hy⟩).trans (hB (e c))
  change ‖fderiv ℝ (evalPolynomial (e.symm (e c))) y‖ ≤ _ at hb
  rw [e.symm_apply_apply] at hb
  have hs := pow_le_pow_left₀ (norm_nonneg _) hb 2
  rw [mul_pow] at hs
  have he : ‖e c‖ ^ 2 = ∫ z in S, (evalPolynomial c z) ^ 2 :=
    LocalInverse.cellPolynomialLinear_norm_sq S hS c
  rw [he] at hs
  rw [add_mul]
  exact add_le_add (hv c y hy) hs

end RitzPk.Obstacle.Inverse
