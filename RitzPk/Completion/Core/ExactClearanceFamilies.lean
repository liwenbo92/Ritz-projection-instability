import RitzPk.Completion.Core.ExactClearanceSelection
import RitzPk.Completion.Core.AffineConstructionInputs
import RitzPk.Completion.Core.CanonicalProduction
import RitzPk.Completion.Public.InnerDomainInterface
import RitzPk.Completion.Geometry.Approximation

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open RitzMain.Geometry RitzPk.Completion.Geometry RitzPk.Completion.Public
open Set Metric Filter
open scoped Topology Classical

variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {Q : ExactClearanceHierarchy Ω} {P : ExactClearanceSupplyData Q k}
  {hd : 2 ≤ d} {ell Λ ν : ℝ}

def exactBoundaryConstant (d : ℕ) : ℝ := (1+Real.sqrt (d:ℝ))/Real.sqrt (d:ℝ)

theorem exactBoundaryConstant_pos (hdp : 0 < d) : 0 < exactBoundaryConstant d := by
  have hs : 0 < Real.sqrt (d:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hdp)
  exact div_pos (add_pos zero_lt_one hs) hs

namespace SelectedExactClearanceFamily
variable (A : SelectedExactClearanceFamily P hd ell Λ ν)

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

def side (J : ℕ) : ℝ := Q.scale (linearLevel A.n0 A.slope J)

theorem side_pos (J : ℕ) : 0 < A.side J := Q.scale_pos _

theorem side_tends : Tendsto A.side atTop (𝓝 0) :=
  Q.scale_tends.comp (linearLevel_tendsto A.n0 A.slope (by have := A.slope_ge_two; omega))

theorem actual_maximum (J : ℕ) :
    (A.family.stage J).maximum = Real.sqrt (d:ℝ)*A.side J := by
  rw [A.stage_eq J]
  exact P.exact_maximum _ (A.ready J) J

theorem cubeCover (J : ℕ) :
    ∃ C : Set (E d), C.Finite ∧
      closure ((A.family.stage J).trial.D : Set (E d)) = ⋃ x ∈ C, ExactCube.cube x (A.side J) := by
  rw [A.stage_eq J]
  exact Q.cubeCover _

theorem strictClearance (J : ℕ) :
    closure ((A.family.stage J).trial.D : Set (E d)) ⊆
      deepInterior (Ω : Set (E d)) (A.side J) := by
  rw [A.stage_eq J]
  exact Q.strictClearance _

theorem deepCore (J : ℕ) :
    deepInterior (Ω : Set (E d)) ((1+Real.sqrt (d:ℝ))*A.side J) ⊆
      ((A.family.stage J).trial.D : Set (E d)) := by
  rw [A.stage_eq J]
  exact Q.deepCore _

theorem reverse_distance (J : ℕ) {y : E d} (hy : y ∈ frontier (Ω : Set (E d))) :
    infDist y (frontier ((A.family.stage J).trial.D : Set (E d))) =
      infDist y ((A.family.stage J).trial.D : Set (E d)) := by
  rw [A.stage_eq J]
  exact Q.reverse_distance _ hy

theorem boundary_gauge (J : ℕ) :
    thicknessGauge Ω (A.side J) ≤
        hausdorffDist (frontier ((A.family.stage J).trial.D : Set (E d)))
          (frontier (Ω : Set (E d))) ∧
      hausdorffDist (frontier ((A.family.stage J).trial.D : Set (E d)))
        (frontier (Ω : Set (E d))) ≤
          thicknessGauge Ω ((1+Real.sqrt (d:ℝ))*A.side J) := by
  rw [A.stage_eq J]
  exact Q.boundary_gauge _

theorem deep (J : ℕ) :
    deepInterior (Ω : Set (E d)) (exactBoundaryConstant d*(A.family.stage J).maximum) ⊆
      ((A.family.stage J).trial.D : Set (E d)) := by
  have hs : 0 < Real.sqrt (d:ℝ) := Q.a_pos
  rw [A.actual_maximum,exactBoundaryConstant,← mul_assoc,div_mul_cancel₀ _ hs.ne']
  exact A.deepCore J

theorem oneSidedBoundary (J : ℕ) {x : E d}
    (hx : x ∈ frontier ((A.family.stage J).trial.D : Set (E d))) :
    infDist x (frontier (Ω : Set (E d))) ≤
      exactBoundaryConstant d*(A.family.stage J).maximum :=
  frontier_clearance_le_of_deepCore (A.strictInner J) (A.deep J) hx

theorem boundary_tends :
    Tendsto (fun J => hausdorffDist (frontier ((A.family.stage J).trial.D : Set (E d)))
      (frontier (Ω : Set (E d)))) atTop (𝓝 0) := by
  have hlev := linearLevel_tendsto A.n0 A.slope (by have := A.slope_ge_two; omega)
  simpa only [Function.comp_apply,A.stage_eq] using! Q.boundary_tends.comp hlev

def boundedExtras (hk : 1≤k) :
    BoundedInnerExtras k hd P.constants ell Λ ν A.family where
  affine := A.affine
  compactStage := A.compactStage
  strictInner := A.strictInner
  domainNested := A.domainNested
  exhausts := A.exhausts
  approximation := A.approximation hk
  gradientConvergence := A.gradientConvergence hk
  boundaryConstant := exactBoundaryConstant d
  boundaryConstant_pos := exactBoundaryConstant_pos Q.dimension_pos
  deep := fun J _ => A.deep J
  oneSidedBoundary := fun J _ x hx => A.oneSidedBoundary J hx
  twoSidedQualitative := A.boundary_tends
  H01Convergence := A.H01Convergence hk

end SelectedExactClearanceFamily
end RitzPk.Completion
