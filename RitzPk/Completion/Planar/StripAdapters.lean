import RitzPk.Seeds.PlanarTraceLinear
import RitzPk.Seeds.StripStrictness

/-!
# Exact semantic/univariate adapters for the original strip

The recovered strip calculation uses `Polynomial ℝ`; the completion
uses actual functions in `totalDegreeSpace 1 k`.  This file identifies
those representations by evaluation, including the highest coefficient
and the actual directional derivative.  It imports neither the planar
geometry producer nor a supplied strip-minimization result.

The recovered source remains unchanged.  Every adapter below has a
proof body; local elaboration of the recovered source and these adapters
is still a separate acceptance step.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set MeasureTheory Polynomial
open scoped BigOperators

variable {k : ℕ}

/-- The one-coordinate Euclidean realization used by physical traces. -/
theorem linePoint_coordinate (x : E 1) : linePoint (x 0) = x := by
  ext i
  fin_cases i
  rfl

theorem linePoint_eq_smul (t : ℝ) : linePoint t = t • linePoint 1 := by
  ext i
  simp [linePoint, PiLp.smul_apply]

theorem linePoint_continuous : Continuous linePoint := by
  have h : Continuous (fun t : ℝ => t • linePoint 1) :=
    continuous_id.smul continuous_const
  simpa only [← linePoint_eq_smul] using h

theorem lineValue_continuous (q : totalDegreeSpace 1 k) : Continuous (lineValue q) :=
  (totalDegree_contDiff q.property).continuous.comp linePoint_continuous

/-- Read every coefficient of a semantic line polynomial, not just its
endpoint values. -/
def linePolynomialOf (q : totalDegreeSpace 1 k) : Polynomial ℝ :=
  linePolynomial ((polynomialEvalEquiv 1 k).symm q) 0 (linePoint 1)

theorem linePolynomialOf_eval (q : totalDegreeSpace 1 k) (t : ℝ) :
    (linePolynomialOf q).eval t = lineValue q t := by
  rw [linePolynomialOf, linePolynomial_eval]
  rw [zero_add, ← linePoint_eq_smul]
  exact congrArg (fun f : totalDegreeSpace 1 k => f.val (linePoint t))
    ((polynomialEvalEquiv 1 k).apply_symm_apply q)

theorem linePolynomialOf_degree (q : totalDegreeSpace 1 k) :
    (linePolynomialOf q).natDegree ≤ k :=
  linePolynomial_natDegree_le _ _ _

theorem polynomial_eq_of_all_evaluations {p q : Polynomial ℝ}
    (h : ∀ t : ℝ, p.eval t = q.eval t) : p = q := by
  apply Polynomial.eq_of_infinite_eval_eq
  exact Set.infinite_univ.mono (fun t _ => h t)

theorem lineValue_injective : Function.Injective (@lineValue k) := by
  intro p q h
  apply Subtype.ext
  funext x
  have he := congrFun h (x 0)
  simpa only [lineValue, linePoint_coordinate] using he

theorem linePolynomialOf_injective : Function.Injective (@linePolynomialOf k) := by
  intro p q h
  apply lineValue_injective
  funext t
  rw [← linePolynomialOf_eval, h, linePolynomialOf_eval]

@[simp] theorem linePolynomialOf_zero :
    linePolynomialOf (0 : totalDegreeSpace 1 k) = 0 := by
  apply polynomial_eq_of_all_evaluations
  intro t
  simp [linePolynomialOf_eval, lineValue]

theorem linePolynomialOf_add (p q : totalDegreeSpace 1 k) :
    linePolynomialOf (p + q) = linePolynomialOf p + linePolynomialOf q := by
  apply polynomial_eq_of_all_evaluations
  intro t
  simp only [Polynomial.eval_add, linePolynomialOf_eval] <;> rfl

theorem linePolynomialOf_smul (r : ℝ) (q : totalDegreeSpace 1 k) :
    linePolynomialOf (r • q) = Polynomial.C r * linePolynomialOf q := by
  apply polynomial_eq_of_all_evaluations
  intro t
  simp only [Polynomial.eval_mul, Polynomial.eval_C, linePolynomialOf_eval] <;> rfl

/-- The coefficient bridge uses the actual one-dimensional exponent
index.  It does not discard the highest-degree component. -/
theorem linePolynomialOf_top (q : totalDegreeSpace 1 k) :
    (linePolynomialOf q).coeff k = lineTopCoefficient k q := by
  classical
  let a : Exponent 1 k := exponentOfNat (fun _ : Fin 1 => k) (by simp)
  have hexp (b : Exponent 1 k) (hb : b ≠ a) : exponent b 0 ≠ k := by
    intro h
    apply hb
    apply Subtype.ext
    funext i
    fin_cases i
    apply Fin.ext
    exact h
  have hpoly : linePolynomialOf q =
      ∑ b : Exponent 1 k,
        Polynomial.C ((polynomialEvalEquiv 1 k).symm q b) *
          Polynomial.X ^ exponent b 0 := by
    simp [linePolynomialOf, linePolynomial, linePoint]
  rw [hpoly, Polynomial.finsetSum_coeff, Finset.sum_eq_single a]
  · simp [Polynomial.coeff_C_mul_X_pow, a, lineTopCoefficient, exponent, exponentOfNat]
  · intro b hb hba
    simp [Polynomial.coeff_C_mul_X_pow, hexp b hba, Ne.symm (hexp b hba)]
  · simp

/-- Embed the line as the first coordinate of the same Euclidean plane
used in the recovered full-field calculation. -/
def stripLineEmbedding : E 1 →ₗ[ℝ] RitzPk.Strip.Plane where
  toFun x := RitzPk.Strip.point (x 0) 0
  map_add' x y := by
    ext i
    fin_cases i <;> simp [RitzPk.Strip.point, PiLp.add_apply]
  map_smul' r x := by
    ext i
    fin_cases i <;> simp [RitzPk.Strip.point, PiLp.smul_apply]

/-- Realize any full bounded-degree formal polynomial as a semantic
Euclidean polynomial.  The inherited plane embedding is restricted by
an actual linear map, rather than asserted to belong to the space. -/
def lineOfPolynomial (p : Polynomial ℝ) (hp : p.natDegree ≤ k) :
    totalDegreeSpace 1 k :=
  ⟨fun x => p.eval (x 0),
    totalDegree_comp_affine (RitzPk.Strip.eval_first_mem p k hp)
      stripLineEmbedding.toAffineMap⟩

@[simp] theorem lineOfPolynomial_value (p : Polynomial ℝ)
    (hp : p.natDegree ≤ k) (t : ℝ) :
    lineValue (lineOfPolynomial p hp) t = p.eval t := rfl

@[simp] theorem linePolynomialOf_lineOfPolynomial (p : Polynomial ℝ)
    (hp : p.natDegree ≤ k) :
    linePolynomialOf (lineOfPolynomial p hp) = p := by
  apply polynomial_eq_of_all_evaluations
  intro t
  rw [linePolynomialOf_eval, lineOfPolynomial_value]

@[simp] theorem lineOfPolynomial_linePolynomialOf (q : totalDegreeSpace 1 k) :
    lineOfPolynomial (linePolynomialOf q) (linePolynomialOf_degree q) = q := by
  apply lineValue_injective
  funext t
  rw [lineOfPolynomial_value, linePolynomialOf_eval]

/-- Exact two-sided representation equivalence.  Addition and scalar
multiplication are additionally recorded by the preceding adapter lemmas. -/
def linePolynomialEquiv (k : ℕ) :
    totalDegreeSpace 1 k ≃ {p : Polynomial ℝ // p.natDegree ≤ k} where
  toFun q := ⟨linePolynomialOf q, linePolynomialOf_degree q⟩
  invFun p := lineOfPolynomial p.val p.property
  left_inv := lineOfPolynomial_linePolynomialOf
  right_inv p := Subtype.ext (linePolynomialOf_lineOfPolynomial p.val p.property)

/-- The semantic directional derivative in the actual coordinate. -/
def lineDerivative (q : totalDegreeSpace 1 k) : totalDegreeSpace 1 k :=
  ⟨directional (linePoint 1) q.val,
    totalDegreeSpace_mono (Nat.sub_le k 1)
      (directional_totalDegree_mem (linePoint 1) q.property)⟩

theorem linePoint_hasDerivAt (t : ℝ) : HasDerivAt linePoint (linePoint 1) t := by
  have he : linePoint = fun s : ℝ => s • linePoint 1 :=
    funext linePoint_eq_smul
  rw [he]
  simpa using (hasDerivAt_id' t).smul_const (linePoint 1)

/-- Formal differentiation is exactly the semantic derivative; endpoint
evaluation is taken only after this identity is proved. -/
theorem lineDerivative_value (q : totalDegreeSpace 1 k) (t : ℝ) :
    lineValue (lineDerivative q) t =
      (Polynomial.derivative (linePolynomialOf q)).eval t := by
  have hs := ((totalDegree_contDiff q.property).differentiable
    (by simp) (linePoint t)).hasFDerivAt.comp_hasDerivAt t (linePoint_hasDerivAt t)
  have hp := (linePolynomialOf q).hasDerivAt t
  have he : (fun s : ℝ => (linePolynomialOf q).eval s) = lineValue q :=
    funext (linePolynomialOf_eval q)
  rw [he] at hp
  exact hs.unique hp

/-- Both the L2 integral and the top correction agree with the recovered
calibration.  This is the same exact norm, not a comparable surrogate. -/
theorem stripPair_eq_exactPair (q y : totalDegreeSpace 1 k) :
    stripPair k q y = RitzPk.Strip.exactPair k (linePolynomialOf q) (linePolynomialOf y) := by
  unfold stripPair RitzPk.Strip.exactPair RitzPk.Strip.moment
  simp only [Polynomial.eval_mul, linePolynomialOf_eval, linePolynomialOf_top]

end RitzPk.Completion.Planar
