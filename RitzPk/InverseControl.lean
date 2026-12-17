import RitzPk.LocalInverse
import RitzPk.FixedError
import RitzPk.CompactInterpolationInterior
import RitzPk.PlanarGradient

/-!
# From inverse-only metric control to both energy bounds
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.LocalEnergy
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter Metric InnerProductSpace
open scoped ENNReal Distributions Topology
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

open RitzPk.Completion RitzPk.Completion.Geometry.FixedChart
variable {k : ℕ} {M : MappedMesh Ω} {c : ℝ}

open RitzMain.Geometry

structure UniformInverse (M : MappedMesh Ω) (r R L : ℝ) : Prop where
  inside : ∀ i, r ≤ physicalInradius (M.T i).refCell
  size : ∀ i, diam (M.T i).refCell ≤ R
  individual : ∀ i, ∃ B : ℝ, ClosedCellBiLipschitz (M.T i) B
  inverse : ∀ i, ∀ᵐ x ∂volume.restrict (M.T i).cell,
    diam (M.T i).cell * ‖fderiv ℝ (M.T i).inverse x‖ ≤ L

theorem fixed_bound (hd : 2 ≤ d) (hk : 1 ≤ k)
    (q : AffineBasis (Fin (d+1)) ℝ (E d)) (L : ℝ) (hL : 0 < L) :
    ∃ c : ℝ, 0 < c ∧ ∀ (Ω : TopologicalSpace.Opens (E d)) (M : MappedMesh Ω),
      InverseOnly M q L → LocalBound M k c := by
  obtain ⟨c,hc,h⟩ := localInverse hd hk q L hL
  exact ⟨c,hc,fun U N hN i => h U N i (hN.reference i) (hN.individual i) (hN.inverse i)⟩

theorem uniform_bound_of_metric (hd : 2 ≤ d) (hk : 1 ≤ k)
    (r R L : ℝ) (hr : 0 < r) (hL : 0 < L) :
    ∃ c : ℝ, 0 < c ∧ ∀ (Ω : TopologicalSpace.Opens (E d)) (M : MappedMesh Ω),
      UniformInverse M r R L → LocalBound M k c := by
  obtain ⟨c,hc,h⟩ := localInverseUniform hd hk r R L hr hL
  exact ⟨c,hc,fun U N hN i => h U N i (hN.inside i) (hN.size i)
    (hN.individual i) (hN.inverse i)⟩

end RitzPk.LocalEnergy
