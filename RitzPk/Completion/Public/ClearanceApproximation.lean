import RitzPk.Completion.Core.ClearanceSelection
import RitzPk.Completion.Core.AffineConstructionInputs
import RitzPk.Completion.Geometry.Approximation

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open RitzMain.Geometry RitzPk.Completion.Geometry RitzPk.Completion.Public
open Set Metric Filter
open scoped Topology Classical

variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {Q : DyadicClearanceHierarchy Ω} {P : ClearanceSupplyData Q k}
  {hd : 2 ≤ d} {ell Λ ν : ℝ}

namespace SelectedClearanceFamily
variable (A : SelectedClearanceFamily P hd ell Λ ν)

theorem affine : A.family.Affine := by
  intro J
  rw [A.stage_eq J]
  trivial

theorem compactStage (J : ℕ) :
    IsCompact (closure ((A.family.stage J).trial.D : Set (E d))) := by
  rw [A.stage_eq J]
  exact Q.compact _

theorem strictInner (J : ℕ) :
    closure ((A.family.stage J).trial.D : Set (E d)) ⊆ (Ω : Set (E d)) := by
  rw [A.stage_eq J]
  exact Q.inside _

theorem strictNested (J : ℕ) :
    closure ((A.family.stage J).trial.D : Set (E d)) ⊆
      ((A.family.stage (J+1)).trial.D : Set (E d)) := by
  rw [A.stage_eq J, A.stage_eq (J+1)]
  apply Q.strictNested_of_lt
  have hM := A.slope_ge_two
  simp only [linearLevel, Nat.mul_add, Nat.mul_one]
  omega

theorem domainNested : A.family.DomainNested := by
  apply monotone_nat_of_le_succ
  intro J
  exact subset_closure.trans (A.strictNested J)

theorem exhausts (K : Set (E d)) (hK : IsCompact K) (hKΩ : K ⊆ (Ω : Set (E d))) :
    ∀ᶠ J in atTop, K ⊆ ((A.family.stage J).trial.D : Set (E d)) := by
  have hlev := linearLevel_tendsto A.n0 A.slope (by have := A.slope_ge_two; omega)
  filter_upwards [hlev.eventually (Q.exhausts K hK hKΩ)] with J hJ
  simpa only [A.stage_eq J] using! hJ

theorem approximation (hk : 1 ≤ k) : A.family.H01Approximation :=
  inner_affine_family_approximation Ω k hk hd .nonnegative P.constants ell Λ ν
    A.family A.affine A.exhausts

theorem gradientConvergence (hk : 1 ≤ k) : A.family.GradientConverges :=
  gradientConverges_of_H01Approximation A.family (A.approximation hk)

theorem H01Convergence (hk : 1 ≤ k) : A.family.H01Converges :=
  H01Converges_of_H01Approximation A.family Q.bounded (A.approximation hk)

theorem actual_maximum_lower (J : ℕ) :
    Q.a*Q.scale (linearLevel A.n0 A.slope J) ≤ (A.family.stage J).maximum := by
  rw [A.stage_eq J]
  exact P.completed_maximum_lower _ (A.ready J) J

theorem clearance_allowance (J : ℕ) :
    (Q.b+1)*Q.scale (linearLevel A.n0 A.slope J) ≤
      ((Q.b+1)/Q.a)*(A.family.stage J).maximum := by
  have hcoef : 0 ≤ (Q.b+1)/Q.a :=
    div_nonneg (by linarith [Q.b_pos]) Q.a_pos.le
  calc
    _ = ((Q.b+1)/Q.a)*(Q.a*Q.scale (linearLevel A.n0 A.slope J)) := by
      field_simp [Q.a_pos.ne'] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (A.actual_maximum_lower J) hcoef

theorem deep (J : ℕ) :
    deepInterior (Ω : Set (E d)) (((Q.b+1)/Q.a)*(A.family.stage J).maximum) ⊆
      ((A.family.stage J).trial.D : Set (E d)) := by
  intro x hx
  have h := Q.deepCore (linearLevel A.n0 A.slope J)
    ⟨hx.1, (A.clearance_allowance J).trans_lt hx.2⟩
  simpa only [A.stage_eq J] using! h

theorem oneSidedBoundary (J : ℕ) {x : E d}
    (hx : x ∈ frontier ((A.family.stage J).trial.D : Set (E d))) :
    infDist x (frontier (Ω : Set (E d))) ≤
      ((Q.b+1)/Q.a)*(A.family.stage J).maximum :=
  frontier_clearance_le_of_deepCore (A.strictInner J) (A.deep J) hx

theorem boundary_gauge (J : ℕ) :
    thicknessGauge Ω (Q.scale (linearLevel A.n0 A.slope J)/2) ≤
        hausdorffDist (frontier ((A.family.stage J).trial.D : Set (E d)))
          (frontier (Ω : Set (E d))) ∧
      hausdorffDist (frontier ((A.family.stage J).trial.D : Set (E d)))
        (frontier (Ω : Set (E d))) ≤
          thicknessGauge Ω ((Q.b+1)*Q.scale (linearLevel A.n0 A.slope J)) := by
  simpa only [A.stage_eq J] using! Q.boundary_gauge (linearLevel A.n0 A.slope J)

theorem boundary_tends :
    Tendsto (fun J => hausdorffDist (frontier ((A.family.stage J).trial.D : Set (E d)))
      (frontier (Ω : Set (E d)))) atTop (𝓝 0) := by
  have hlev := linearLevel_tendsto A.n0 A.slope (by have := A.slope_ge_two; omega)
  simpa only [A.stage_eq] using! Q.boundary_tends.comp hlev

end SelectedClearanceFamily

namespace EnclosedSeed

/-- With the original canonical inputs supplied, construct actual geometry
and a full-Pk supply before the logarithmic unit and grading parameters.
This returns the real selected family, rather than assuming a final supply.
It does not construct the generic all-degree enclosed seed or its canonical
inputs, and its structural constants may depend on the fixed ambient set. -/
theorem canonical_clearance_selected_exists (S : EnclosedSeed d k)
    (hd : 2 ≤ d) (hk : 1 ≤ k) (I : S.CanonicalInputs (by omega : 0 < k))
    (Ω : TopologicalSpace.Opens (E d))
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (hne : (Ω : Set (E d)).Nonempty) :
    ∃ Q : DyadicClearanceHierarchy Ω, ∃ P : ClearanceSupplyData Q k,
      ∀ ell Λ ν : ℝ, 0 < ell → 0 < Λ → 1 < ν →
        Nonempty (SelectedClearanceFamily P hd ell Λ ν) := by
  obtain ⟨Q⟩ := dyadicClearanceHierarchy_exists (by omega : 0 < d) hΩ hne
  have hsupply : Nonempty (ClearanceSupplyData Q k) := by
    cases d with
    | zero => omega
    | succ n => exact S.canonical_clearance_supply (by omega) I hd Ω Q
  obtain ⟨P⟩ := hsupply
  exact ⟨Q, P, fun ell Λ ν hell hΛ hν => P.select hd ell Λ ν hell hΛ hν⟩

end EnclosedSeed
end RitzPk.Completion
