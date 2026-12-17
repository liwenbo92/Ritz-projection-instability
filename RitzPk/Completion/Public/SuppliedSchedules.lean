import RitzPk.Completion.Public.SuppliedMeshes
import RitzPk.Completion.Public.SuppliedSelectedConstruction
import RitzPk.Completion.Public.SuppliedPolynomialConstruction

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Filter MeasureTheory Metric
open RitzMain.Analysis.ScaleSelection
open scoped Topology Distributions ENNReal BigOperators

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

theorem M04 (hd : 2 ≤ d) (k q : ℕ) (hk : 1 ≤ k) (hq : 1 ≤ q)
    (O : TopologicalSpace.Opens (E d)) (hne : (O : Set (E d)).Nonempty)
    (B : SuppliedMappedFamily Ω) (P : ControlledPolynomialSupply O B q)
    (ell : ℝ) (hell : 0 < ell) (D : DyadicSupply B ell) (subpower : B.Subpower) :
    ∃ C : StructuralConstants d Ω, C.support ⊆ (O : Set (E d)) ∧
      ∃ derivativeFactor : ℝ, 1 ≤ derivativeFactor ∧
      ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
      ∃ F : StrongFamily Ω k hd .nonnegative C ell Λ ν,
        ∃ offset slope : ℕ, 1 ≤ slope ∧
        ∃ R : ∀ J, OneHostReplacement (B.mesh (linearLevel offset slope J)),
          (∀ J, F.stage J = .mapped (B.domain (linearLevel offset slope J)) (R J).mesh) ∧
          (∀ J, (R J).mesh.PolynomialGeometryOn q) ∧
          (∀ j : ℕ, 2 ≤ j → j ≤ q → ∀ J i x,
            x ∈ ((R J).mesh.T i).refCell →
              ‖iteratedFDeriv ℝ j ((R J).mesh.T i).forward x‖ ≤
                derivativeFactor*P.forwardConstant j*(Metric.diam ((R J).mesh.T i).cell)^j) ∧
          (∀ u : H01 O, Tendsto (fun J => ‖H01_gradient Ω
            (H01_inclusion P.originalInside u -
              (F.stage J).ambientOperator Ω (F.inner J) hd
                (H01_inclusion P.originalInside u))‖) atTop (𝓝 0)) := by
  obtain ⟨S⟩ := enclosedSeedExists d k hd hk
  exact SuppliedPolynomial.polynomial_completion_from_seed S hd hk hq O hne B P ell hell D subpower

end RitzPk.Completion.Public
