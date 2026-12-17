import RitzPk.Completion.Public.BackgroundSeed
import RitzPk.Completion.Core.AllDegree
import RitzPk.Completion.Public.UniformBoundedClearance
import RitzPk.Completion.Core.UnboundedClearanceFamilies
import RitzPk.Completion.Core.ConnectedFiniteClearanceFamilies
import RitzPk.Completion.Core.JohnClearanceFamilies

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev Set Filter Metric
open scoped Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- Connectedness and strict closure nesting are additional construction
facts, not consequences of shape regularity or of reference nesting. -/
structure ConnectedInnerExtras (k : ℕ) (hd : 2 ≤ d) (C : StructuralConstants d Ω)
    (ell Λ ν : ℝ) (F : StrongFamily Ω k hd .nonnegative C ell Λ ν)
    extends InnerExtras k hd C ell Λ ν F where
  connected : ∀ J, IsConnected ((F.stage J).trial.D : Set (E d))
  skip : ℕ
  skip_pos : 0 < skip
  strictNested : ∀ J, closure ((F.stage J).trial.D : Set (E d)) ⊆
    ((F.stage (J+skip)).trial.D : Set (E d))

structure FiniteComponents (Ω : TopologicalSpace.Opens (E d)) where
  count : ℕ
  positive : 0 < count
  component : Fin count → TopologicalSpace.Opens (E d)
  connected : ∀ i, IsConnected (component i : Set (E d))
  disjoint : Pairwise (fun i j => Disjoint (component i : Set (E d)) (component j : Set (E d)))
  union_eq : (⋃ i, (component i : Set (E d))) = (Ω : Set (E d))

/-- Literal component labels are retained, not only a cardinality. The
whole computational domains have strict closure nesting after one fixed
skip. No assertion about holes or other higher topology is included. -/
structure FiniteComponentInnerExtras (parts : FiniteComponents Ω) (k : ℕ)
    (hd : 2 ≤ d) (C : StructuralConstants d Ω) (ell Λ ν : ℝ)
    (F : StrongFamily Ω k hd .nonnegative C ell Λ ν) where
  inner : InnerExtras k hd C ell Λ ν F
  stageParts : ∀ J, FiniteComponents (F.stage J).trial.D
  labels : ∀ J, Fin (stageParts J).count ≃ Fin parts.count
  count_eq : ∀ J, (stageParts J).count = parts.count
  inComponent : ∀ J i, ((stageParts J).component i : Set (E d)) ⊆
    (parts.component (labels J i) : Set (E d))
  skip : ℕ
  skip_pos : 0 < skip
  strictNested : ∀ J, closure ((F.stage J).trial.D : Set (E d)) ⊆
    ((F.stage (J+skip)).trial.D : Set (E d))

/-- A length-parameter upper-speed John curve, pointing from x to a
fixed center.  The increasing clearance c*t is the arclength-type
assumption responsible for a linear reverse boundary estimate. -/
structure JohnGeometry (Ω : TopologicalSpace.Opens (E d)) where
  center : E d
  centerInside : center ∈ (Ω : Set (E d))
  constant : ℝ
  positive : 0 < constant
  curves : ∀ x ∈ (Ω : Set (E d)), ∃ length : ℝ, 0 ≤ length ∧
    ∃ path : ℝ → E d, path 0 = x ∧ path length = center ∧
      LipschitzOnWith 1 path (Icc 0 length) ∧
      ∀ t ∈ Icc 0 length, path t ∈ (Ω : Set (E d)) ∧
        constant*t ≤ infDist (path t) (Ω : Set (E d))ᶜ

/-- The linear inner-core inclusion and both boundary directions refer
to the SAME connected inner family. A is an ambient-dependent geometric
constant fixed before grading, not a modification of LocalStrength. -/
structure JohnInnerExtras (k : ℕ) (hd : 2 ≤ d) (C : StructuralConstants d Ω)
    (ell Λ ν A : ℝ) (F : StrongFamily Ω k hd .nonnegative C ell Λ ν) where
  connected : ConnectedInnerExtras k hd C ell Λ ν F
  bounded : BoundedInnerExtras k hd C ell Λ ν F
  boundaryConstant_le : bounded.boundaryConstant ≤ A
  deep : ∀ J, 1 ≤ J → deepInterior (Ω : Set (E d))
    (A*(F.stage J).maximum) ⊆ ((F.stage J).trial.D : Set (E d))
  reverseBoundary : ∀ J, 1 ≤ J → ∀ x ∈ frontier (Ω : Set (E d)),
    infDist x (frontier ((F.stage J).trial.D : Set (E d))) ≤ A*(F.stage J).maximum
  twoSided : ∀ J, 1 ≤ J → hausdorffDist
    (frontier ((F.stage J).trial.D : Set (E d))) (frontier (Ω : Set (E d))) ≤
      A*(F.stage J).maximum

end RitzPk.Completion.Public
