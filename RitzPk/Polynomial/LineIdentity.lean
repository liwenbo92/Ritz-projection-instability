import RitzPk.Polynomial.AffineSubstitution
import RitzPk.Analysis.PolynomialCellGradient
import Mathlib.Algebra.Polynomial.Roots

/-! Polynomial identity on an actual open set. No coordinates of an Lp
representative are evaluated at a boundary. The proof restricts to a line
through an interior point, and uses the univariate polynomial root theorem.
This establishes uniqueness of polynomial FUNCTIONS; coefficient injectivity
is a separate theorem. -/
noncomputable section
set_option autoImplicit false

namespace RitzPk
open RitzMain.Analysis.Sobolev Set MeasureTheory Polynomial
open scoped BigOperators

variable {d k : ℕ}

def linePolynomial (c : Coefficients d k) (a b : E d) : Polynomial ℝ :=
  ∑ α, C (c α) * ∏ i, (C (a i) + C (b i) * X) ^ exponent α i

theorem linePolynomial_eval (c : Coefficients d k) (a b : E d) (t : ℝ) :
    (linePolynomial c a b).eval t = evalPolynomial c (a + t • b) := by
  change (evalRingHom t) (linePolynomial c a b) = _
  simp only [linePolynomial, evalPolynomial, monomial, map_sum, map_prod, map_mul,
    map_add, map_pow]
  simp [mul_comm _ t]

/-- A polynomial which vanishes on a nonempty open subset vanishes as an
actual function on the whole Euclidean space. In particular this is valid
in dimension zero, without a spurious nonempty directional basis premise. -/
theorem evalPolynomial_eq_zero_of_eqOn_open (c : Coefficients d k)
    {U : Set (E d)} (hU : IsOpen U) (hne : U.Nonempty)
    (hz : ∀ x ∈ U, evalPolynomial c x = 0) : evalPolynomial c = 0 := by
  obtain ⟨a, ha⟩ := hne
  funext y
  let b := y - a
  have hc : Continuous (fun t : ℝ => a + t • b) := continuous_const.add (continuous_id.smul continuous_const)
  have hpre : IsOpen ((fun t : ℝ => a + t • b) ⁻¹' U) := hU.preimage hc
  have h0 : (0 : ℝ) ∈ (fun t : ℝ => a + t • b) ⁻¹' U := by simpa using ha
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hpre 0 h0
  have hinf : Set.Infinite {t : ℝ | (linePolynomial c a b).eval t = (0 : Polynomial ℝ).eval t} := by
    apply (Set.Ioo_infinite (show -r < r by linarith)).mono
    intro t ht
    have hmem : t ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ht
    rw [Set.mem_setOf_eq, linePolynomial_eval, Polynomial.eval_zero]
    exact hz _ (hball hmem)
  have hp : linePolynomial c a b = 0 := Polynomial.eq_of_infinite_eval_eq _ _ hinf
  have he := congrArg (Polynomial.eval 1) hp
  rw [linePolynomial_eval, Polynomial.eval_zero, one_smul] at he
  have hab : a+b = y := by dsimp [b]; abel
  rw [hab] at he
  exact he

theorem totalDegree_eq_zero_of_eqOn_open {f : E d → ℝ} (hf : f ∈ totalDegreeSpace d k)
    {U : Set (E d)} (hU : IsOpen U) (hne : U.Nonempty) (hz : ∀ x ∈ U, f x = 0) : f = 0 := by
  obtain ⟨c,rfl⟩ := (mem_totalDegreeSpace_iff f).mp hf
  exact evalPolynomial_eq_zero_of_eqOn_open c hU hne hz

theorem totalDegree_eq_of_eqOn_open {l : ℕ} {f g : E d → ℝ}
    (hf : f ∈ totalDegreeSpace d k) (hg : g ∈ totalDegreeSpace d l)
    {U : Set (E d)} (hU : IsOpen U) (hne : U.Nonempty) (he : EqOn f g U) : f = g := by
  have hmem : f - g ∈ totalDegreeSpace d (max k l) :=
    (totalDegreeSpace d (max k l)).sub_mem
      (totalDegreeSpace_mono (le_max_left k l) hf) (totalDegreeSpace_mono (le_max_right k l) hg)
  apply sub_eq_zero.mp
  apply totalDegree_eq_zero_of_eqOn_open hmem hU hne
  intro x hx
  change f x - g x = 0
  rw [he hx, sub_self]

theorem totalDegree_eq_of_ae_eq_on_open {l : ℕ} {f g : E d → ℝ}
    (hf : f ∈ totalDegreeSpace d k) (hg : g ∈ totalDegreeSpace d l)
    {U : Set (E d)} (hU : IsOpen U) (hne : U.Nonempty)
    (he : f =ᵐ[volume.restrict U] g) : f = g := by
  apply totalDegree_eq_of_eqOn_open hf hg hU hne
  intro x hx
  exact continuous_eq_on_closure_of_ae_eq_on_open (totalDegree_contDiff hf).continuous
    (totalDegree_contDiff hg).continuous hU he (subset_closure hx)

/-- On a cell containing a nonempty open subset, the actual polynomial
function representative is unique, even before coefficient injectivity. -/
theorem totalDegree_eq_of_ae_eq_on_cell {l : ℕ} {f g : E d → ℝ}
    (hf : f ∈ totalDegreeSpace d k) (hg : g ∈ totalDegreeSpace d l)
    {S : Set (E d)} (hS : MeasurableSet S) (hne : (interior S).Nonempty)
    (he : f =ᵐ[volume.restrict S] g) : f = g := by
  apply totalDegree_eq_of_ae_eq_on_open hf hg isOpen_interior hne
  apply (ae_restrict_iff' isOpen_interior.measurableSet).mpr
  filter_upwards [(ae_restrict_iff' hS).mp he] with x hx hmem
  exact hx (interior_subset hmem)

end RitzPk
