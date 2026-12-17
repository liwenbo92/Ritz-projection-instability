import RitzPk.CatalogV9EveryMember
import RitzPk.CatalogV9Selected
import RitzPk.PositiveEnumeration
import RitzPk.MappedSequence
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev Set Filter MeasureTheory PositiveTests
open scoped Classical ENNReal Topology Distributions
variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)} {C : StructuralConstants d Ω}
  {hd : 2 ≤ d} {ell Λ ν : ℝ}

open Geometry.FixedGrid

theorem enumerated_v09 (hd : 2 ≤ d) (k : ℕ) (hk : 1 ≤ k)
    (B : MappedCatalogue Ω) (normalized : B.GloballyNormalized)
    (hne : (Ω : Set (E d)).Nonempty) (ell : ℝ) (hell : 0 < ell)
    (sizeBound : ∀ i, (B.realization i).mesh.maxDiameter ≤ ell) :
    ∃ C : StructuralConstants d Ω, ∃ K : ℝ, 0 < K ∧ ∀ requested : ℕ → ℕ,
      ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
        ∃ X : EveryMemberCompletion B k hd C ell Λ ν requested, X.family.Positive ∧ ∀ i,
        (X.completion i).finalMesh.MetricBounds K ∧
        (X.completion i).prepared = dyadicMesh (B.realization i)
          (linearLevel X.offset X.slope (X.family.depth i)) := by
  obtain ⟨S⟩ := enclosedSeedExists d k hd hk
  obtain ⟨C,K,hK,hC⟩ := SuppliedFamily.every_v09 S hd hk B normalized hne ell hell sizeBound
  obtain ⟨A⟩ := buffer_exists C
  refine ⟨A.constants,K,hK,?_⟩
  intro requested Λ ν hΛ hν
  obtain ⟨X,hX⟩ := hC requested Λ ν hΛ hν
  obtain ⟨P⟩ := A.scheduled X.family (fun j => by
    rw [X.stage_eq j]
    exact A.constants.inside)
  exact ⟨{
    family := P.family
    tests := X.tests
    obligation := X.obligation
    requested_le := X.requested_le
    refinementTests := X.refinementTests
    offset := X.offset
    slope := X.slope
    slope_pos := X.slope_pos
    refLower := X.refLower
    refUpper := X.refUpper
    refLower_pos := X.refLower_pos
    refUpper_pos := X.refUpper_pos
    depth_formula := X.depth_formula
    completion := X.completion
    prepared_eq := X.prepared_eq
    stage_eq := X.stage_eq
    grading := X.grading
    finiteTests := X.finiteTests
    approximation := X.approximation
    logConstant := X.logConstant
    logConstant_pos := X.logConstant_pos
    log_actual_depth := X.log_actual_depth
    powerConstant := X.powerConstant / 5
    exponent := X.exponent
    powerConstant_pos := div_pos X.powerConstant_pos (by norm_num)
    exponent_pos := X.exponent_pos
    power := fun j => P.lower (X.power j)
    allLogPowers := P.allLogPowers X.allLogPowers }, P.positive,hX⟩

theorem consecutive_v09 (hd : 2 ≤ d) (k : ℕ) (hk : 1 ≤ k)
    (B : MappedCatalogue Ω) (normalized : B.GloballyNormalized)
    (hne : (Ω : Set (E d)).Nonempty) (ell : ℝ) (hell : 0 < ell)
    (sizeBound : ∀ i, (B.realization i).mesh.maxDiameter ≤ ell) :
    ∃ C : StructuralConstants d Ω, ∃ A : Buffer C, ∃ K : ℝ, 0 < K ∧ ∀ requested : ℕ → ℕ,
      ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
      ∃ F : StrongFamily Ω k hd .real C ell Λ ν,
      ∃ X : SelectedRefiningCompletion B F requested,
      ∃ G : StrongFamily Ω k hd .nonnegative A.constants ell Λ ν,
        G.stage = F.stage ∧ G.logConstant = F.logConstant ∧
        (∀ j, ((F.stage j).output hd (F.source j)).toReal / 5 ≤
          ((G.stage j).output hd (G.source j)).toReal) ∧
        (∀ j, (X.completion j).finalMesh.MetricBounds K ∧
          (X.completion j).prepared = dyadicMesh (B.realization (X.index j))
            (linearLevel X.offset X.slope j)) ∧
        ∃ w, MappedSequence G (fun j => (X.completion j).finalMesh) w := by
  obtain ⟨S⟩ := enclosedSeedExists d k hd hk
  obtain ⟨C,K,hK,hC⟩ := SuppliedFamily.selected_v09 S hd hk B normalized hne ell hell sizeBound
  obtain ⟨A⟩ := buffer_exists C
  refine ⟨C,A,K,hK,?_⟩
  intro requested Λ ν hΛ hν
  obtain ⟨F,X,hX⟩ := hC requested Λ ν hΛ hν
  have hi (j) : A.constants.support ⊆ ((F.stage j).trial.D : Set (E d)) := by
    rw [X.stage_eq j]
    exact A.constants.inside
  obtain ⟨G,hs,hl,hga,hgc,ho⟩ := A.strong F hi
  have ha := hga X.approximation
  have hc := hgc X.convergence
  exact ⟨F,X,G,hs,hl,ho,hX,explicit_of_mapped G _
    (fun j => (congrFun hs j).trans (X.stage_eq j)) ha
    (Geometry.gradientConverges_of_H01Approximation G ha) hc⟩

end RitzPk.Completion.Public
