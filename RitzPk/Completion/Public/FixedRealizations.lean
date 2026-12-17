import RitzPk.Completion.Core.AllDegree
import RitzPk.Completion.Public.ExactAffine
import RitzPk.Completion.Core.Domains
import RitzPk.Completion.Core.StructuralConstantRebase
import RitzPk.Completion.Geometry.HostTransport
import RitzPk.Completion.Geometry.PersistentFixedHistory
import RitzPk.Completion.Geometry.PersistentFixedFamilyApproximation

/-! Exact fixed-map branches.  H10 is signed; positive endpoints below
consume the separate padded-support construction.  Finite-family
uniformity does not assert a common mesh or cross-family nesting. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev Set Filter
open scoped Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

structure FixedFamilyExtras (R : FixedRealization Ω) (k : ℕ) (hd : 2 ≤ d)
    (C : StructuralConstants d Ω) (ell Λ ν : ℝ)
    (F : StrongFamily Ω k hd .nonnegative C ell Λ ν) where
  mesh : ℕ → MappedMesh Ω
  stage : ∀ J, F.stage J = PhysicalStage.mapped Ω (mesh J)
  unchanged : ∀ J, FixedRefinement R (mesh J)
  referenceRefinement : ∀ J, MappedSubdivision
    (fun _ => k) (mesh J).T (fun _ => k) (mesh (J+1)).T
  approximation : F.H01Approximation
  gradientConvergence : F.GradientConverges
  H01Convergence : F.H01Converges

def FixedRealizationStrong (R : FixedRealization Ω) (k : ℕ) (hd : 2 ≤ d) (ell : ℝ) : Prop :=
  StrongTheorem Ω k hd .nonnegative ell
    (fun C Λ ν F => Nonempty (FixedFamilyExtras R k hd C ell Λ ν F))

namespace FixedFamilyExtras
variable {R : FixedRealization Ω} {k : ℕ} {hd : 2 ≤ d}
  {C D : StructuralConstants d Ω} {ell Λ ν : ℝ}
  {F : StrongFamily Ω k hd .nonnegative C ell Λ ν}

/-- The original stage identity supplies exactness on the actual Ω. -/
theorem exactDomain (X : FixedFamilyExtras R k hd C ell Λ ν F) : F.Exact := by
  intro J
  simp only [X.stage J, PhysicalStage.trial_domain, PhysicalStage.domain]

/-- All reference maps, refinements, approximation and convergence
witnesses concern the unchanged stage and ambient operator. -/
def rebase (X : FixedFamilyExtras R k hd C ell Λ ν F) (hC : C.WeakensTo D) :
    FixedFamilyExtras R k hd D ell Λ ν (F.rebaseExact hC X.exactDomain) where
  mesh := X.mesh
  stage := X.stage
  unchanged := X.unchanged
  referenceRefinement := X.referenceRefinement
  approximation := X.approximation
  gradientConvergence := X.gradientConvergence
  H01Convergence := X.H01Convergence

end FixedFamilyExtras

theorem fixed_realization_from_seed (hd : 2 ≤ d) (R : FixedRealization Ω)
    (hne : (Ω : Set (E d)).Nonempty) (k : ℕ) (hk : 1 ≤ k)
    (S : EnclosedSeed d k) (ell : ℝ) (hell : 0 < ell) :
    FixedRealizationStrong R k hd ell := by
  obtain ⟨C, κref, hκref, hproduce⟩ :=
    Geometry.PersistentFixed.exists_persistent_raw_histories hd R S hk
  refine ⟨C.structural, ?_⟩
  intro Λ ν hΛ hν
  obtain ⟨W⟩ := RitzPk.Completion.PersistentFixed.clock_exists C Λ ν hΛ hν 0
  obtain ⟨H, raw, hsame, hshape⟩ :=
    hproduce W.level W.strictly_increasing (W.level_positive 0)
  obtain ⟨F, hF⟩ := RitzPk.Completion.PersistentFixed.History.strongFamily
    W H hd ell hell hΛ hν
  let A : RitzPk.Completion.PersistentFixed.Selected R k C 0 hd ell Λ ν :=
    ⟨W, H, F, hF⟩
  have hconv := A.convergence_of_raw raw hsame hκref hshape hk
  exact ⟨F, ⟨{
    mesh := H.mesh
    stage := hF
    unchanged := H.unchanged
    referenceRefinement := fun J => H.refinement J k
    approximation := hconv.1
    gradientConvergence := hconv.2.1
    H01Convergence := hconv.2.2 }⟩⟩

theorem G02 (hd : 2 ≤ d) (R : FixedRealization Ω)
    (hne : (Ω : Set (E d)).Nonempty) (k : ℕ) (hk : 1 ≤ k)
    (ell : ℝ) (hell : 0 < ell) : FixedRealizationStrong R k hd ell := by
  obtain ⟨S⟩ := enclosedSeedExists d k hd hk
  exact fixed_realization_from_seed hd R hne k hk S ell hell

theorem G03 {I : Type*} [Fintype I]
    (hd : 2 ≤ d) (R : I → FixedRealization Ω)
    (hne : (Ω : Set (E d)).Nonempty) (k : ℕ) (hk : 1 ≤ k)
    (ell : ℝ) (hell : 0 < ell) :
    ∃ C : StructuralConstants d Ω, ∀ i : I, ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
      ∃ F : StrongFamily Ω k hd .nonnegative C ell Λ ν,
        Nonempty (FixedFamilyExtras (R i) k hd C ell Λ ν F) := by
  classical
  have each := fun i => G02 hd (R i) hne k hk ell hell
  by_cases hI : Nonempty I
  · have hex : ∀ i : I, ∃ C : StructuralConstants d Ω,
        ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
          ∃ F : StrongFamily Ω k hd .nonnegative C ell Λ ν,
            Nonempty (FixedFamilyExtras (R i) k hd C ell Λ ν F) := each
    choose C hC using hex
    obtain ⟨D, hsupport, hD⟩ := StructuralConstants.exists_common C
    refine ⟨D, ?_⟩
    intro i Λ ν hΛ hν
    obtain ⟨F, ⟨X⟩⟩ := hC i Λ ν hΛ hν
    exact ⟨F.rebaseExact (hD i) X.exactDomain, ⟨X.rebase (hD i)⟩⟩
  · refine ⟨StructuralConstants.emptyChoice d Ω, ?_⟩
    intro i
    exact False.elim (hI ⟨i⟩)

end RitzPk.Completion.Public
