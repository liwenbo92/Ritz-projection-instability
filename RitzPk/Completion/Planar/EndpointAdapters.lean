import RitzPk.Completion.Planar.StripAdapters

/-!
# Concrete endpoint calibration from the recovered complete strip norm

The producer constructs the actual Rodrigues endpoint polynomials and
transports the exact pairing, endpoint and derivative identities.  It
does not assume a `FullStripLift`, physical geometry, a cap limit or the
desired calibration itself.  All inherited source files are unchanged.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Polynomial

/-- Endpoint representers in the complete norm, including its top coefficient. -/
structure EndpointCalibration (k : ℕ) where
  Kone : totalDegreeSpace 1 k
  phi : totalDegreeSpace 1 k
  right : ∀ q, stripPair k q Kone = lineValue q 1
  left : ∀ q, stripPair k q phi = lineValue q 0 / (k*(k+1) : ℝ)
  phi_zero : lineValue phi 0 = 1
  phi_one : lineValue phi 1 = 0
  sign_derivative : (-1:ℝ)^(k+1)*lineValue (lineDerivative Kone) 0 = (k*(k+1) : ℝ)

theorem recovered_endpointOne_signed_derivative (k : ℕ) (hk : 0 < k) :
    (-1 : ℝ)^(k+1) * (Polynomial.derivative (RitzPk.Strip.endpointOne k)).eval 0 =
      (k*(k+1) : ℝ) := by
  have hd : (Polynomial.derivative (RitzPk.Strip.endpointOne k)).eval 0 =
      (-1 : ℝ)^(k+1) * (k : ℝ) * (k+1 : ℝ) := by
    rw [RitzPk.Strip.endpointOne, Polynomial.derivative_mul, Polynomial.derivative_X]
    simp [RitzPk.Strip.legendre_derivative_zero k hk]
  have hs : (-1 : ℝ)^(k+1) * (-1 : ℝ)^(k+1) = 1 := by
    rw [← mul_pow]
    norm_num
  rw [hd]
  calc
    _ = ((-1 : ℝ)^(k+1) * (-1 : ℝ)^(k+1)) * (k : ℝ) * (k+1 : ℝ) := by ring
    _ = _ := by rw [hs]; ring

/-- Explicit P-ENDPOINT-CALIBRATION producer.  The witness contains the
whole degree-k polynomial, not an endpoint-only substitute. -/
def recoveredEndpointCalibration (k : ℕ) (hk : 0 < k) : EndpointCalibration k where
  Kone := lineOfPolynomial (RitzPk.Strip.endpointOne k)
    (RitzPk.Strip.endpointOne_degree k hk)
  phi := lineOfPolynomial (RitzPk.Strip.endpointProfile k)
    (RitzPk.Strip.endpointProfile_degree k hk)
  right := by
    intro q
    rw [stripPair_eq_exactPair, linePolynomialOf_lineOfPolynomial,
      RitzPk.Strip.exactPair_symm,
      RitzPk.Strip.endpointOne_rep k hk _ (linePolynomialOf_degree q),
      linePolynomialOf_eval]
  left := by
    intro q
    rw [stripPair_eq_exactPair, linePolynomialOf_lineOfPolynomial,
      RitzPk.Strip.exactPair_symm,
      RitzPk.Strip.endpointProfile_rep k hk _ (linePolynomialOf_degree q),
      linePolynomialOf_eval]
  phi_zero := (RitzPk.Strip.endpointProfile_values k hk).1
  phi_one := (RitzPk.Strip.endpointProfile_values k hk).2
  sign_derivative := by
    rw [lineDerivative_value, linePolynomialOf_lineOfPolynomial]
    exact recovered_endpointOne_signed_derivative k hk

/-- The inherited endpoint contract, now supplied by exact recovered
calibration plus proved representation adapters.  Elaboration is NOT_RUN. -/
theorem endpointCalibration_exists (k : ℕ) (hk : 0 < k) : Nonempty (EndpointCalibration k) :=
  ⟨recoveredEndpointCalibration k hk⟩

end RitzPk.Completion.Planar
