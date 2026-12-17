import RitzPk.Completion.Geometry.IntrinsicPresentation

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev Set Filter Metric
open scoped Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

theorem intrinsic_presentation (hd : 2 ≤ d) (q : ℕ) (hq : 1 ≤ q)
    (Ω : TopologicalSpace.Opens (E d))
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (hne : (Ω : Set (E d)).Nonempty)
    (hreg : HasIntrinsicBelowOneBoundary Ω q) :
    ∃ P : BoundaryPresentation Ω q, P.RateClassR := by
  exact Geometry.P18.all_exponents_presentation hd hq hΩ hne hreg

end RitzPk.Completion.Public
