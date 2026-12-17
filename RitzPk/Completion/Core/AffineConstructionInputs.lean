import RitzPk.Completion.Core.CanonicalInputs
import RitzPk.Completion.Core.AffineHierarchy
import RitzPk.Completion.Core.AffineSelection
import RitzPk.Completion.Core.TestApproximation
import RitzPk.Completion.Core.AffineTestInterpolation
import RitzPk.Completion.Core.AffineInsertionFamily
import RitzPk.Completion.Core.AffineInsertionSimilarity
import RitzPk.Completion.Core.AffineInsertionSource
import RitzPk.Completion.Core.AffineInsertionCanonicalGeometry
import RitzPk.Completion.Core.AffineInsertionPlaced
import RitzPk.Completion.Core.AffineInsertionSupply
import RitzPk.Analysis.Refinement

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection Set Filter
open scoped Distributions Topology

variable {d : ℕ}

theorem insert_canonical_in_affine_hierarchy (hd : 2 ≤ d)
    (Ω : TopologicalSpace.Opens (E d))
    (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (hne : (Ω : Set (E d)).Nonempty) (M : BoundaryFittedMesh Ω)
    (H : AffineHierarchy Ω M) (k : ℕ) (hk : 0 < k)
    (S : EnclosedSeed d k) (I : S.CanonicalInputs hk) :
    Nonempty (AffineSupplyData Ω (fun _ => Ω) (fun _ => hΩ) k) := by
  cases d with
  | zero => omega
  | succ n => exact S.canonical_affine_supply hk I hd Ω hΩ hne M H

theorem exact_affine_supply_from_inputs (hd : 2 ≤ d)
    (Ω : TopologicalSpace.Opens (E d))
    (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (hne : (Ω : Set (E d)).Nonempty) (M : BoundaryFittedMesh Ω)
    (k : ℕ) (hk : 0 < k) (S : EnclosedSeed d k) (I : S.CanonicalInputs hk) :
    Nonempty (AffineSupplyData Ω (fun _ => Ω) (fun _ => hΩ) k) := by
  obtain ⟨H⟩ := exists_affineHierarchy hd Ω hΩ hne M
  exact insert_canonical_in_affine_hierarchy hd Ω hΩ hne M H k hk S I

theorem affine_compact_test_approximation
    (Ω : TopologicalSpace.Opens (E d)) (k : ℕ) (hk : 1 ≤ k) (hd : 2 ≤ d)
    (T : ℕ → PhysicalStage d k) (hinner : ∀ J, (T J).trial.D ≤ Ω)
    (haffine : ∀ J, (T J).IsAffine)
    (κ : ℝ) (hκ : 0 < κ) (hshape : ∀ J, (T J).ShapeBound κ)
    (hfine : Tendsto (fun J => (T J).maximum) atTop (𝓝 0))
    (hexhaust : ∀ K : Set (E d), IsCompact K → K ⊆ (Ω : Set (E d)) →
      ∀ᶠ J in atTop, K ⊆ ((T J).trial.D : Set (E d)))
    (φ : TestFunction Ω ℝ ⊤) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ J in atTop, ∃ v : (T J).ambientSpace Ω (hinner J),
      ‖H01_test Ω φ-(v : H01 Ω)‖ < ε := by
  exact affine_compact_test_approximation_from_nodal Ω k hk hd T hinner
    haffine κ hκ hshape hfine hexhaust φ ε hε

/-- Compact-test interpolation extends by the verified H01 closure to
all ambient inputs, including on an unbounded ambient open set. -/
theorem inner_affine_family_approximation
    (Ω : TopologicalSpace.Opens (E d)) (k : ℕ) (hk : 1 ≤ k)
    (hd : 2 ≤ d) (sign : SourceSign) (C : StructuralConstants d Ω)
    (ell Λ ν : ℝ) (F : StrongFamily Ω k hd sign C ell Λ ν)
    (haffine : F.Affine)
    (hexhaust : ∀ K : Set (E d), IsCompact K → K ⊆ (Ω : Set (E d)) →
      ∀ᶠ J in atTop, K ⊆ ((F.stage J).trial.D : Set (E d))) :
    F.H01Approximation := by
  apply F.H01Approximation_of_tests
  exact affine_compact_test_approximation Ω k hk hd F.stage F.inner haffine
    C.shape C.shape_pos F.shape F.maximumTendsToZero hexhaust

/-- Exact domains supply the compact-exhaustion premise at every stage.
No finite-element nesting is required for this all-later approximation.
The boundedness argument is retained for compatibility with public G01;
the density reduction itself uses no Poincare inequality. -/
theorem exact_affine_family_approximation
    (Ω : TopologicalSpace.Opens (E d))
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (k : ℕ) (hk : 1 ≤ k)
    (hd : 2 ≤ d) (sign : SourceSign) (C : StructuralConstants d Ω)
    (ell Λ ν : ℝ) (F : StrongFamily Ω k hd sign C ell Λ ν)
    (hexact : F.Exact) (haffine : F.Affine) : F.H01Approximation := by
  apply inner_affine_family_approximation Ω k hk hd sign C ell Λ ν F haffine
  intro K hK hKΩ
  exact Eventually.of_forall (fun J => by simpa only [hexact J] using hKΩ)

end RitzPk.Completion
