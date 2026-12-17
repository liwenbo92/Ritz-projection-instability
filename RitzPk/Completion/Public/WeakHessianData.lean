import RitzMain.Analysis.L2WeakGradient

/-! Weak second derivatives on an open cell, isolated from the family
construction. This is the original endpoint contract. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev Set Filter Metric MeasureTheory
open scoped Topology ENNReal Distributions

variable {d : ℕ}

/-- Actual weak second derivative, tested on the open cell. The a.e.
Fréchet derivative and integration-by-parts identity are both retained;
C^(1,1) never means a continuous second derivative. -/
structure WeakHessianOn (f : E d → E d) (U : TopologicalSpace.Opens (E d)) where
  field : E d → E d →L[ℝ] (E d →L[ℝ] E d)
  memLp : MemLp field ∞ (volume.restrict (U : Set (E d)))
  differentiates : ∀ᵐ x ∂volume.restrict (U : Set (E d)),
    HasFDerivAt (fderiv ℝ f) (field x) x
  integrableLeft : ∀ (φ : TestFunction U ℝ ⊤) (v w z : E d),
    IntegrableOn (fun x => inner ℝ z ((fderiv ℝ f x) w)*fderiv ℝ φ x v)
      (U : Set (E d)) volume
  integrableRight : ∀ (φ : TestFunction U ℝ ⊤) (v w z : E d),
    IntegrableOn (fun x => inner ℝ z (field x v w)*φ x) (U : Set (E d)) volume
  weakIdentity : ∀ (φ : TestFunction U ℝ ⊤) (v w z : E d),
    (∫ x in (U : Set (E d)), inner ℝ z ((fderiv ℝ f x) w)*fderiv ℝ φ x v) =
      -(∫ x in (U : Set (E d)), inner ℝ z (field x v w)*φ x)

end RitzPk.Completion.Public
