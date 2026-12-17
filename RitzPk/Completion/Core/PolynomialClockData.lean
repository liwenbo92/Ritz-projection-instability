import RitzPk.Completion.Core.PolynomialScalarClock
import RitzPk.Completion.Core.PolynomialGeometry

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion
open RitzMain.Analysis.Sobolev Set Filter Metric
open scoped Topology

structure SingleClockGeometryConstants where
  scaleUnit : ℝ
  scaleUnit_pos : 0 < scaleUnit
  rho : ℝ
  rho_pos : 0 < rho
  rho_lt_one : rho < 1
  (minimumFactor maximumLower maximumUpper boundaryLower boundaryUpper : ℝ)
  minimumFactor_pos : 0 < minimumFactor
  maximumLower_pos : 0 < maximumLower
  maximumUpper_pos : 0 < maximumUpper
  boundaryLower_pos : 0 < boundaryLower
  boundaryUpper_pos : 0 < boundaryUpper
  separation : ℕ
  separation_pos : 0 < separation

/-- The same literal level controls the coarse maximum and every boundary
cell. The actual minimum additionally contains the amplifier contraction.
Full reference/lifted nesting is supplied, never physical-domain nesting. -/
structure SingleClockPolynomialExtras {d q k : ℕ}
    {Ω B : TopologicalSpace.Opens (E d)} {hd : 2 ≤ d}
    {C : StructuralConstants d B} {ell Λ ν : ℝ}
    {F : StrongFamily B k hd .nonnegative C ell Λ ν}
    (X : MovingPolynomialExtras Ω B q k hd C ell Λ ν F)
    (K : SingleClockGeometryConstants) where
  (offset step : ℕ)
  separated : K.separation ≤ step
  level : ℕ → ℕ
  levelFormula : ∀ J, level J = offset+step*(J+1)
  referenceHistory : MovingReferenceHistory X
  maximum : ∀ J,
    K.maximumLower*polynomialDyadicScale K.scaleUnit (level J) ≤ (F.stage J).maximum ∧
      (F.stage J).maximum ≤ K.maximumUpper*polynomialDyadicScale K.scaleUnit (level J)
  boundaryWitness : ∀ J, ∃ i : Fin (X.mesh J).n,
    (((X.mesh J).T i).cell ∩ frontier ((F.stage J).trial.D : Set (E d))).Nonempty
  boundary : ∀ J i,
    (((X.mesh J).T i).cell ∩ frontier ((F.stage J).trial.D : Set (E d))).Nonempty →
    K.boundaryLower*polynomialDyadicScale K.scaleUnit (level J) ≤
        Metric.diam ((X.mesh J).T i).cell ∧
      Metric.diam ((X.mesh J).T i).cell ≤
        K.boundaryUpper*polynomialDyadicScale K.scaleUnit (level J)
  minimum : ∀ J, K.minimumFactor*polynomialDyadicScale K.scaleUnit (level J)*K.rho^(J+1) ≤
    (F.stage J).minimum

end RitzPk.Completion
