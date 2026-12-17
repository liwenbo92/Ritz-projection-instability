import RitzPk.Polynomial.LineIdentity
import RitzPk.Analysis.FullAffinePk
import Mathlib.Algebra.MvPolynomial.Funext

/-! Exact coefficient identification via Mathlib's multivariate polynomial
function extensionality (over an infinite integral domain). The finite
coefficient coding is not a tensor-product space. No second development
of the library's polynomial identity theorem is needed. -/
noncomputable section
set_option autoImplicit false

namespace RitzPk
open RitzMain.Analysis.Sobolev Set MeasureTheory
open scoped BigOperators
variable {d k : ℕ}

def exponentFinsupp (a : Exponent d k) : Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (exponent a)

@[simp] theorem exponentFinsupp_apply (a : Exponent d k) (i : Fin d) :
    exponentFinsupp a i = exponent a i := by simp [exponentFinsupp]

theorem exponentFinsupp_injective : Function.Injective (@exponentFinsupp d k) := by
  intro a b h
  apply Subtype.ext
  funext i
  apply Fin.ext
  have he := congrArg (fun z : Fin d →₀ ℕ => z i) h
  simpa only [exponentFinsupp_apply, exponent] using he

def coefficientPolynomial (c : Coefficients d k) : MvPolynomial (Fin d) ℝ :=
  ∑ a, MvPolynomial.monomial (exponentFinsupp a) (c a)

theorem coefficientPolynomial_coeff (c : Coefficients d k) (a : Exponent d k) :
    (coefficientPolynomial c).coeff (exponentFinsupp a) = c a := by
  classical
  rw [coefficientPolynomial, MvPolynomial.coeff_sum, Finset.sum_eq_single a]
  · simp
  · intro b hb hba
    rw [MvPolynomial.coeff_monomial, if_neg (fun he => hba (exponentFinsupp_injective he))]
  · simp

theorem coefficientPolynomial_eval (c : Coefficients d k) (x : E d) :
    MvPolynomial.eval (fun i => x i) (coefficientPolynomial c) = evalPolynomial c x := by
  classical
  rw [coefficientPolynomial, map_sum]
  unfold evalPolynomial
  apply Finset.sum_congr rfl
  intro a ha
  rw [MvPolynomial.eval_monomial]
  congr 1
  unfold Finsupp.prod monomial
  simp only [exponentFinsupp_apply]
  apply Finset.prod_subset (Finset.subset_univ _)
  intro i hi hnot
  have hz : exponentFinsupp a i = 0 := by
    by_contra hne
    exact hnot (Finsupp.mem_support_iff.mpr hne)
  rw [← exponentFinsupp_apply a i, hz, pow_zero]

theorem polynomialEval_injective : Function.Injective (@evalPolynomial d k) := by
  intro a b hab
  have hp : coefficientPolynomial a = coefficientPolynomial b := by
    apply MvPolynomial.funext
    intro x
    let y : E d := WithLp.toLp 2 x
    change MvPolynomial.eval (fun i => y i) (coefficientPolynomial a) =
      MvPolynomial.eval (fun i => y i) (coefficientPolynomial b)
    rw [coefficientPolynomial_eval, coefficientPolynomial_eval, hab]
  funext i
  rw [← coefficientPolynomial_coeff a i, hp, coefficientPolynomial_coeff]

/-- The finite representation is exactly a linear equivalence onto the
whole evaluation image. This does not assert a nodal assembly result. -/
def polynomialEvalEquiv (d k : ℕ) : Coefficients d k ≃ₗ[ℝ] totalDegreeSpace d k :=
  LinearEquiv.ofInjective (polynomialEvalLinear d k) polynomialEval_injective

theorem cellPolynomialLinear_injective (S : Set (E d)) (hS : MeasurableSet S)
    (hb : Bornology.IsBounded S) (hne : (interior S).Nonempty) :
    Function.Injective (cellPolynomialLinear k S hS hb) := by
  intro a b hab
  apply polynomialEval_injective
  apply totalDegree_eq_of_ae_eq_on_cell
    (show evalPolynomial a ∈ totalDegreeSpace d k from ⟨a,rfl⟩)
    (show evalPolynomial b ∈ totalDegreeSpace d k from ⟨b,rfl⟩) hS hne
  have he := cellPolynomialLinear_ae k S hS hb b
  rw [← hab] at he
  exact (cellPolynomialLinear_ae k S hS hb a).symm.trans he

def cellPolynomialEquiv (S : Set (E d)) (hS : MeasurableSet S)
    (hb : Bornology.IsBounded S) (hne : (interior S).Nonempty) :
    Coefficients d k ≃ₗ[ℝ] cellPolynomialSpace k S hS hb :=
  LinearEquiv.ofInjective (cellPolynomialLinear k S hS hb)
    (cellPolynomialLinear_injective S hS hb hne)

end RitzPk
