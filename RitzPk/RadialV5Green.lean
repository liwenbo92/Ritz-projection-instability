import RitzPk.RadialV5Weak
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace RitzPk.PlanarV5
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Filter Metric
open scoped Classical ENNReal Topology
local notation "V" => E 2
local notation "P" => V →ᵃ[ℝ] ℝ
variable {Ω : TopologicalSpace.Opens V}
open LocalEnergy Completion
variable (M : BoundaryFittedMesh Ω) (hΩ : Bornology.IsBounded (Ω : Set V))
local notation "T" => simplicialTopCells M.complex
local notation "cell" => simplicialTopCellHull M.complex
local notation "F" => simplicialFullPk Ω 1 M.complex
local notation "R" => meshRitz (by decide) Ω hΩ 1 M
local notation "H" => M.maxDiameter
local notation "L" => (1+|Real.log M.minDiameter|)

include hΩ in
theorem max_bounds (hne : (Ω : Set V).Nonempty) :
    0 < M.minDiameter ∧ M.minDiameter ≤ H ∧ H ≤ diam (closure (Ω : Set V)) := by
  obtain ⟨s,hs⟩ := (M.minDiameter_isLeast hne).1
  obtain ⟨t,ht⟩ := (M.maxDiameter_isGreatest hne).1
  refine ⟨(triangle_positive M s).trans_eq hs,(M.minDiameter_isLeast hne).2
    (M.maxDiameter_isGreatest hne).1,?_⟩
  rw [← ht]
  apply diam_mono _ hΩ.closure
  rw [← M.carrier_eq]
  exact _root_.Geometry.SimplicialComplex.convexHull_subset_space t.property.1

theorem green_uniform (hne : (Ω : Set V).Nonempty) {κ : ℝ} (hk : M.ShapeBound κ)
    (s : T) {z : V} (hz : z ∈ cell s) (δ : P) (G : H01 Ω)
    (hd : ∀ p : P, (∫ x in cell s, δ x * p x) = p z)
    (hg : ∀ w : H01 Ω, H01_dirichlet Ω G w = ∫ x in cell s, δ x * H01_value Ω w x) :
    ‖H01_gradient Ω (G-R G)‖^2 ≤ energyCost Ω κ * L := by
  obtain ⟨p,hp,_,hn⟩ := kernel_norm M hk s hz
  have hK := simplicialTopCellHull_isCompact M.complex s
  have he : p = δ := by
    apply gram_injective hK (convex_convexHull ℝ _) (triangle_interior M s)
    exact LinearMap.ext fun q => (hp q).trans (hd q).symm
  subst p
  exact (residual_contracts M hΩ G).trans (energy_bound M hΩ hne s δ hn G (hg G))

theorem green_moment (hne : (Ω : Set V).Nonempty) {κ : ℝ} (hk : M.ShapeBound κ)
    (s : T) {z : V} (hz : z ∈ cell s) (hz' : z ∈ Ω) (δ : P) (G : H01 Ω)
    (hd : ∀ p : P, (∫ x in cell s, δ x * p x) = p z)
    (hg : ∀ w : H01 Ω, H01_dirichlet Ω G w = ∫ x in cell s, δ x * H01_value Ω w x) :
    2*H*(∫ x in (Ω : Set V), ‖H01_gradient Ω (G-R G) x‖) ≤
      moment (G-R G) z + (energyCost Ω κ + diskCost Ω)*H^2*L := by
  obtain ⟨hm,h1,h2⟩ := max_bounds M hΩ hne
  apply (radial_weak hΩ hz' hm h1 h2 (G-R G)).trans
  linarith only [mul_le_mul_of_nonneg_left (green_uniform M hΩ hne hk s hz δ G hd hg)
    (sq_nonneg H)]

end RitzPk.PlanarV5
