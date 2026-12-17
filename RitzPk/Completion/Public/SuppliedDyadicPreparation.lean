import RitzPk.Completion.Public.SuppliedScheduleInterface
import RitzPk.Completion.Core.FixedRefinementObligations
import RitzPk.Completion.Geometry.UniformFixedGridPreparation

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Public.SuppliedDyadic
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Filter
open RitzMain.Analysis.ScaleSelection
open Geometry.FixedGrid
open scoped Classical Distributions Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- The original dense-test record is inhabited by actual smooth tests
from the H01 closure. The list is independent of a refinement request. -/
theorem denseTests_exists (Ω : TopologicalSpace.Opens (E d)) : Nonempty (DenseTests Ω) := by
  obtain ⟨test,hdense⟩ := exists_dense_smooth_tests Ω
  exact ⟨⟨test,hdense⟩⟩

/-- Complete original all-later records with an explicit equality to
the prescribed dyadic hierarchy. Thresholds dominate every requested
integer, and no mesh is selected merely at a fortuitous single level. -/
theorem allLaterRefinementTests_exists (hd : 0 < d)
    (B : MappedCatalogue Ω) (k : ℕ) (hk : 1 ≤ k)
    (tests : DenseTests Ω) (requested : ℕ → ℕ) :
    ∃ threshold : ℕ → ℕ, (∀ i, requested i ≤ threshold i) ∧
      ∃ A : AllLaterRefinementTests B k tests threshold,
        ∀ i r, A.mesh i r = dyadicMesh (B.realization i) r := by
  obtain ⟨threshold,hrequested,hlater⟩ :=
    exists_allLater_dyadic_test_thresholds hd B.realization k hk tests.test requested
  let A : AllLaterRefinementTests B k tests threshold := {
    mesh := fun i r => dyadicMesh (B.realization i) r
    original := fun i r => dyadicFixedRefinement (B.realization i) r
    inclusion := fun i r s hrs => dyadic_fullSpace_mono (B.realization i) k hrs
    allLater := hlater }
  exact ⟨threshold,hrequested,A,fun _ _ => rfl⟩

/-- The common preparation constants and actual dense-test list precede
every request. Each returned original record uses the same dyadic meshes
that satisfy the uniform geometric bounds, including the true old
minimum and maximum. The actual local insertion remains a separate duty. -/
theorem uniform_preparation_exists (hd : 0 < d)
    (B : MappedCatalogue Ω) (normalized : B.GloballyNormalized)
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ a b κp Lp : ℝ, 0 < a ∧ 0 < b ∧ 0 < κp ∧ 0 < Lp ∧
      ∃ tests : DenseTests Ω, ∀ requested : ℕ → ℕ,
        ∃ threshold : ℕ → ℕ, (∀ i, requested i ≤ threshold i) ∧
          ∃ A : AllLaterRefinementTests B k tests threshold,
            (∀ i r, A.mesh i r = dyadicMesh (B.realization i) r) ∧
            ∀ i r, (A.mesh i r).ShapeBound κp ∧ (A.mesh i r).MetricBounds Lp ∧
              a*dyadic r*(B.realization i).mesh.minDiameter ≤ (A.mesh i r).minDiameter ∧
              (A.mesh i r).maxDiameter ≤ b*dyadic r*(B.realization i).mesh.maxDiameter := by
  obtain ⟨L,hL,hmetric⟩ := normalized
  obtain ⟨a,b,κp,Lp,ha,hb,hκp,hLp,hgeometry⟩ :=
    exists_uniform_dyadic_refinements hd L B.shape hL B.shape_pos
  obtain ⟨tests⟩ := denseTests_exists Ω
  refine ⟨a,b,κp,Lp,ha,hb,hκp,hLp,tests,?_⟩
  intro requested
  obtain ⟨threshold,hrequested,A,hA⟩ :=
    allLaterRefinementTests_exists hd B k hk tests requested
  refine ⟨threshold,hrequested,A,hA,?_⟩
  intro i r
  rw [hA i r]
  simpa only [dyadic,one_div] using
    (hgeometry Ω (B.realization i) (hmetric i) (B.shapes i) r).2

end RitzPk.Completion.Public.SuppliedDyadic
