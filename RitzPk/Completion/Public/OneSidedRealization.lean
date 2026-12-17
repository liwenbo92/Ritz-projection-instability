import RitzPk.Completion.Geometry.AffineImageFixed
import RitzPk.Completion.Public.FlowAffineStage
import RitzPk.Completion.Public.FlowWithHierarchy
import RitzPk.Completion.Public.FixedRealizations

/-!
# Fixed exact realization and the unchanged-map family
This file is independent of the boundary layer estimates and of G06.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev Set Filter Metric MeasureTheory
open scoped Topology ENNReal Classical

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

theorem oneSided_realization
    (hd : 2 ≤ d) (Ω : TopologicalSpace.Opens (E d))
    (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (hne : (Ω : Set (E d)).Nonempty)
    (hLip : HasOneSidedLipschitzBoundary (Ω : Set (E d))) :
    Nonempty (FixedRealization Ω) := by
  obtain ⟨P,⟨Q⟩⟩ := flow_with_hierarchy hd hΩ hne hLip
  obtain ⟨D,M,e,L,hL,he,hk,hj⟩ := flow_affine_stage hd P Q
  exact Geometry.fixed_realization_of_affine_image hΩ hne M e L hL he hk hj

/-- A single exact finite realization works simultaneously for every
solution degree and every positive grading length. The conclusion
retains unchanged-map refinement and the three convergence statements.
The additional boundary-layer conditions in G04 are separate. -/
theorem oneSided_fixed_strong
    (hd : 2 ≤ d) (Ω : TopologicalSpace.Opens (E d))
    (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (hne : (Ω : Set (E d)).Nonempty)
    (hLip : HasOneSidedLipschitzBoundary (Ω : Set (E d))) :
    ∃ R : FixedRealization Ω, ∀ k : ℕ, 1 ≤ k → ∀ ell : ℝ, 0 < ell →
      FixedRealizationStrong R k hd ell := by
  obtain ⟨R⟩ := oneSided_realization hd Ω hΩ hne hLip
  exact ⟨R,fun k hk ell hell => G02 hd R hne k hk ell hell⟩

end RitzPk.Completion.Public
