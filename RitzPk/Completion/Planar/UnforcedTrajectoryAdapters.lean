import RitzPk.Completion.Planar.TrajectoryVariations
import RitzPk.Seeds.PlanarTrajectoryLimits

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set MeasureTheory Polynomial
open scoped BigOperators Classical

variable {k : ℕ}

/-- The all-coefficient version of the existing top-coefficient bridge. -/
theorem linePolynomialOf_coefficient (q : totalDegreeSpace 1 k) (a : Exponent 1 k) :
    (linePolynomialOf q).coeff (exponent a 0) =
      (polynomialEvalEquiv 1 k).symm q a := by
  classical
  have hexp (b : Exponent 1 k) (hb : b ≠ a) : exponent b 0 ≠ exponent a 0 := by
    intro h
    apply hb
    apply Subtype.ext
    funext i
    fin_cases i
    exact Fin.ext h
  have hpoly : linePolynomialOf q =
      ∑ b : Exponent 1 k,
        Polynomial.C ((polynomialEvalEquiv 1 k).symm q b) *
          Polynomial.X ^ exponent b 0 := by
    simp [linePolynomialOf, linePolynomial, linePoint]
  rw [hpoly, Polynomial.finsetSum_coeff, Finset.sum_eq_single a]
  · simp [Polynomial.coeff_C_mul_X_pow]
  · intro b hb hba
    simp [Polynomial.coeff_C_mul_X_pow, hexp b hba, Ne.symm (hexp b hba)]
  · simp

@[simp] theorem lineOfPolynomial_coefficient (p : Polynomial ℝ)
    (hp : p.natDegree ≤ k) (a : Exponent 1 k) :
    (polynomialEvalEquiv 1 k).symm (lineOfPolynomial p hp) a =
      p.coeff (exponent a 0) := by
  have h := linePolynomialOf_coefficient (lineOfPolynomial p hp) a
  rw [linePolynomialOf_lineOfPolynomial] at h
  exact h.symm

/-- Multiplication by the anchored factor keeps every coefficient. -/
theorem anchored_coefficient_zero (p : Polynomial ℝ) :
    (RitzPk.Strip.anchored p).coeff 0 = p.coeff 0 := by
  simp [RitzPk.Strip.anchored,sub_mul]

theorem anchored_coefficient_succ (p : Polynomial ℝ) (j : ℕ) :
    (RitzPk.Strip.anchored p).coeff (j+1) = p.coeff (j+1)-p.coeff j := by
  simp [RitzPk.Strip.anchored,sub_mul,Polynomial.coeff_X_mul]

theorem anchored_coeff_hasDerivAt (p v : ℝ → Polynomial ℝ) (s : ℝ)
    (h : ∀ j, HasDerivAt (fun r => (p r).coeff j) ((v s).coeff j) s) (j : ℕ) :
    HasDerivAt (fun r => (RitzPk.Strip.anchored (p r)).coeff j)
      ((RitzPk.Strip.anchored (v s)).coeff j) s := by
  cases j with
  | zero => simpa only [anchored_coefficient_zero] using h 0
  | succ j => simpa only [anchored_coefficient_succ] using! (h (j+1)).sub (h j)

theorem anchored_coeff_continuous (p : ℝ → Polynomial ℝ)
    (h : ∀ j, Continuous (fun s => (p s).coeff j)) (j : ℕ) :
    Continuous (fun s => (RitzPk.Strip.anchored (p s)).coeff j) := by
  cases j with
  | zero => simpa only [anchored_coefficient_zero] using h 0
  | succ j => simpa only [anchored_coefficient_succ] using! (h (j+1)).sub (h j)

/-- The c velocity is still a complete degree-k polynomial. -/
theorem commonVel_degree (hk : 0 < k) (theta mu : ℝ)
    (p0 c0 : Polynomial ℝ) (s : ℝ) :
    (RitzPk.Strip.commonVel k theta mu p0 c0 s).natDegree ≤ k := by
  apply (Polynomial.natDegree_sub_le _ _).trans
  apply max_le
    (RitzPk.Strip.unforcedControl_degree k hk theta mu p0 s)
  have hp := RitzPk.Strip.commonPath_degree k theta mu p0 c0 s
  have hd := RitzPk.Strip.derivN_degree_le
    (RitzPk.Strip.commonPath k theta mu p0 c0 s) 1
  change (Polynomial.derivative (RitzPk.Strip.commonPath k theta mu p0 c0 s)).natDegree ≤
    (RitzPk.Strip.commonPath k theta mu p0 c0 s).natDegree-1 at hd
  exact (Polynomial.natDegree_mul_le).trans (by rw [Polynomial.natDegree_X]; omega)

theorem commonVel_anchor (hk : 0 < k) (theta mu : ℝ) (hmu : mu < 1)
    (p0 c0 : Polynomial ℝ) (s : ℝ) :
    (RitzPk.Strip.commonVel k theta mu p0 c0 s).eval 0 = 0 := by
  simp [RitzPk.Strip.commonVel,RitzPk.Strip.unforcedControl_anchor k hk theta mu hmu]

theorem commonPath_coefficient_continuous (hk : 0 < k) (theta mu : ℝ) (hmu : mu < 1)
    (p0 c0 : Polynomial ℝ) (j : ℕ) :
    Continuous (fun s => (RitzPk.Strip.commonPath k theta mu p0 c0 s).coeff j) :=
  continuous_iff_continuousAt.mpr (fun s =>
    (RitzPk.Strip.commonPath_deriv k hk theta mu hmu p0 c0 j s).continuousAt)

theorem unforcedControl_coefficient_continuous (theta mu : ℝ)
    (p0 : Polynomial ℝ) (j : ℕ) :
    Continuous (fun s => (RitzPk.Strip.unforcedControl k theta mu p0 s).coeff j) := by
  simp_rw [RitzPk.Strip.unforcedControl_coeff_modes,RitzPk.Strip.decMode]
  exact (continuous_const.mul (Real.continuous_exp.comp
    (continuous_const.mul continuous_id))).add
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id)))

theorem commonVel_coefficient_continuous (hk : 0 < k) (theta mu : ℝ) (hmu : mu < 1)
    (p0 c0 : Polynomial ℝ) (j : ℕ) :
    Continuous (fun s => (RitzPk.Strip.commonVel k theta mu p0 c0 s).coeff j) := by
  simp_rw [RitzPk.Strip.commonVel_coeff]
  exact (unforcedControl_coefficient_continuous (k := k) theta mu p0 j).sub
    (continuous_const.mul (commonPath_coefficient_continuous hk theta mu hmu p0 c0 j))

/-- Every complete q polynomial anchored at 1 has the exact factor
q=(1-X)p of degree below k, including q=0. -/
theorem lineAnchor_factor_exists (hk : 0 < k) (q : lineAnchor k 1) :
    ∃ p : Polynomial ℝ, p.natDegree < k ∧
      RitzPk.Strip.anchored p = linePolynomialOf q.val := by
  let Q := linePolynomialOf q.val
  by_cases hQ : Q = 0
  · refine ⟨0,by simpa using hk,?_⟩
    simpa only [RitzPk.Strip.anchored,mul_zero] using hQ.symm
  have hroot : Q.IsRoot 1 := by
    change (linePolynomialOf q.val).eval 1 = 0
    rw [linePolynomialOf_eval]
    exact q.property
  obtain ⟨p,hp⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  have hpne : p ≠ 0 := by
    intro hp0
    apply hQ
    rw [hp,hp0,mul_zero]
  have hdeg := linePolynomialOf_degree q.val
  have he := congrArg Polynomial.natDegree hp
  rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero (1:ℝ)) hpne,
    Polynomial.natDegree_X_sub_C] at he
  have hpdeg : p.natDegree < k := by change Q.natDegree ≤ k at hdeg; omega
  refine ⟨-p,by simpa using hpdeg,?_⟩
  change RitzPk.Strip.anchored (-p) = Q
  rw [hp]
  simp only [RitzPk.Strip.anchored,map_one]
  ring

def lineAnchorFactor (hk : 0 < k) (q : lineAnchor k 1) : Polynomial ℝ :=
  Classical.choose (lineAnchor_factor_exists hk q)

theorem lineAnchorFactor_degree (hk : 0 < k) (q : lineAnchor k 1) :
    (lineAnchorFactor hk q).natDegree < k :=
  (Classical.choose_spec (lineAnchor_factor_exists hk q)).1

theorem lineAnchorFactor_identity (hk : 0 < k) (q : lineAnchor k 1) :
    RitzPk.Strip.anchored (lineAnchorFactor hk q) = linePolynomialOf q.val :=
  (Classical.choose_spec (lineAnchor_factor_exists hk q)).2

theorem lineAnchorFactor_endpoint (hk : 0 < k) (q : lineAnchor k 1) :
    (lineAnchorFactor hk q).eval 0 = lineValue q.val 0 := by
  have h := congrArg (fun p : Polynomial ℝ => p.eval 0) (lineAnchorFactor_identity hk q)
  simpa [RitzPk.Strip.anchored,linePolynomialOf_eval] using h

end RitzPk.Completion.Planar
