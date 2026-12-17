import RitzPk.Polynomial.PhysicalGradient
import RitzMain.Analysis.SimplicialAffineP1
import RitzMain.Realization.AffineNodalEssentialSup

/-! Polynomial representatives on actual convex cells. Closed-cell weak
gradient equality uses convex frontier nullness. The representative
identity on a closure is separate from injectivity of polynomial coefficients. -/
noncomputable section
set_option autoImplicit false

namespace RitzPk
open RitzMain.Analysis.Sobolev MeasureTheory Set

variable {d : ℕ}

theorem H01_gradient_eq_polynomialGradient_on_convex (Ω : TopologicalSpace.Opens (E d))
    (u : H01 Ω) (S : Set (E d)) (hS : Convex ℝ S) {k : ℕ} (c : Coefficients d k)
    (hvalue : H01_value Ω u =ᵐ[volume.restrict S] evalPolynomial c) :
    H01_gradient Ω u =ᵐ[volume.restrict S] gradient (evalPolynomial c) := by
  rw [convex_restrictVolume_eq_interior S hS] at hvalue ⊢
  exact H01_gradient_eq_polynomialGradient_ae_on Ω u isOpen_interior c hvalue

/-- AE equality implies literal equality on the closure of an open set
for actual continuous representatives. No point evaluation of Lp. -/
theorem continuous_eq_on_closure_of_ae_eq_on_open {f g : E d → ℝ}
    (hf : Continuous f) (hg : Continuous g) {U : Set (E d)} (hU : IsOpen U)
    (h : f =ᵐ[volume.restrict U] g) {x : E d} (hx : x ∈ closure U) : f x = g x := by
  have hb : ∀ᵐ y ∂(volume : Measure (E d)), y ∈ U → ‖f y - g y‖ ≤ (0 : ℝ) := by
    filter_upwards [(ae_restrict_iff' hU.measurableSet).mp h] with y hy hmem
    rw [hy hmem, sub_self, norm_zero]
  have hn := continuous_norm_le_on_closure_of_ae_le_on_open (fun y => f y - g y)
    (hf.sub hg) hU 0 hb hx
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hn (norm_nonneg _)))

theorem polynomialRepresentatives_eq_on_closure {k l : ℕ} (a : Coefficients d k)
    (b : Coefficients d l) {U : Set (E d)} (hU : IsOpen U)
    (h : evalPolynomial a =ᵐ[volume.restrict U] evalPolynomial b) :
    ∀ x ∈ closure U, evalPolynomial a x = evalPolynomial b x := by
  intro x hx
  exact continuous_eq_on_closure_of_ae_eq_on_open (evalPolynomial_contDiff a).continuous
    (evalPolynomial_contDiff b).continuous hU h hx

/-- Actual physical cell energy, not an abstract stiffness surrogate.
The polynomial gradient varies with x at higher degree. -/
theorem polynomial_cell_energy (Ω : TopologicalSpace.Opens (E d)) (u v : H01 Ω)
    (S : Set (E d)) (hS : Convex ℝ S) {k l : ℕ}
    (a : Coefficients d k) (b : Coefficients d l)
    (ha : H01_value Ω u =ᵐ[volume.restrict S] evalPolynomial a)
    (hb : H01_value Ω v =ᵐ[volume.restrict S] evalPolynomial b) :
    (∫ x in S, inner ℝ (H01_gradient Ω u x) (H01_gradient Ω v x)) =
      ∫ x in S, inner ℝ (gradient (evalPolynomial a) x) (gradient (evalPolynomial b) x) := by
  have hga := H01_gradient_eq_polynomialGradient_on_convex Ω u S hS a ha
  have hgb := H01_gradient_eq_polynomialGradient_on_convex Ω v S hS b hb
  apply integral_congr_ae
  filter_upwards [hga,hgb] with x hx hy
  rw [hx,hy]

end RitzPk
