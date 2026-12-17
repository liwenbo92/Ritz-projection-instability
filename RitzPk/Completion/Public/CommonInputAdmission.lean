import RitzPk.Completion.Core.PolynomialGeometry
import RitzPk.Completion.Inputs.Catalogue
import RitzPk.Completion.Public.FixedRealizations

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev RitzPk.Completion.Inputs Set MeasureTheory Filter
open scoped Topology ENNReal

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- A reconstructed realization with one physical affine reservoir.
The core is chosen before any later degree or grading request. -/
structure AffineCoreRealization (Ω : TopologicalSpace.Opens (E d))
    extends FixedRealization Ω where
  core : Set (E d)
  coreCompact : IsCompact core
  coreInterior : (interior core).Nonempty
  coreInside : core ⊆ (Ω : Set (E d))
  affineAtCore : ∀ i, ((mesh.T i).cell ∩ core).Nonempty → mesh.WholeMapAffine i

structure SmoothAffineCoreRealization (Ω : TopologicalSpace.Opens (E d))
    extends AffineCoreRealization Ω where
  regular : ∀ m : ℕ, ∀ i, RegularCellExtension (mesh.T i) m

structure RegularAffineCoreRealization (Ω : TopologicalSpace.Opens (E d)) (q : ℕ)
    extends AffineCoreRealization Ω where
  regular : ∀ i, RegularCellExtension (mesh.T i) q

def OneSidedSmoothBoundary (Ω : TopologicalSpace.Opens (E d)) : Prop :=
  ∀ z ∈ frontier (Ω : Set (E d)),
    ∃ G : RitzMain.Geometry.BoundaryGraph (Ω : Set (E d)) z,
      ContDiffOn ℝ (↑(⊤ : ℕ∞)) G.height (Metric.ball 0 G.radius)

/-- The fixed input and the varying smooth witnesses share one actual
support region. Constants c and gamma can be fixed before q elsewhere. -/
def CommonExactAtRate (R : AffineCoreRealization Ω) {ε : ℝ}
    (U : CommonInput Ω ε) (k : ℕ) (hd : 2 ≤ d) (ell c γ : ℝ) : Prop :=
  ∃ C : StructuralConstants d Ω, C.signal = c ∧ C.growth = γ ∧
    tsupport U.value ⊆ C.support ∧ C.support ⊆ R.core ∧
    ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
      ∃ F : StrongFamily Ω k hd .nonnegative C ell Λ ν,
        FixedInputGrowth F U.u ∧
        Nonempty (FixedFamilyExtras R.toFixedRealization k hd C ell Λ ν F)

end RitzPk.Completion.Public
