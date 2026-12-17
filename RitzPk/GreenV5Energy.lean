import RitzPk.GreenV5Local
import RitzPk.LocalLog
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace RitzPk.PlanarV5
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Filter Metric
open scoped Classical ENNReal Topology
local notation "V" => E 2
local notation "P" => V →ᵃ[ℝ] ℝ
variable {K : Set V}

variable {Ω : TopologicalSpace.Opens V} (M : BoundaryFittedMesh Ω)
local notation "T" => simplicialTopCells M.complex
local notation "cell" => simplicialTopCellHull M.complex

open LocalEnergy Completion InnerProductSpace

def energyCost (Ω : TopologicalSpace.Opens V) (κ : ℝ) :=
  32 * domainLog Ω * ((2*κ)^2*64/unitArea)

theorem energy_bound (hΩ : Bornology.IsBounded (Ω : Set V))
    (hne : (Ω : Set V).Nonempty) (s : T) {κ : ℝ} (p : P)
    (hn : diam (cell s)^2 * (∫ x in cell s, (p x)^2) ≤ (2*κ)^2 * 64 / unitArea)
    (G : H01 Ω) (hg : H01_dirichlet Ω G G = ∫ x in cell s, p x * H01_value Ω G x) :
    ‖H01_gradient Ω G‖^2 ≤ energyCost Ω κ * (1+|Real.log M.minDiameter|) := by
  obtain ⟨w,hw,he⟩ := cell_dual (simplicialTopCellHull_isCompact _ s) p
  have hb : 0 < domainLog Ω := zero_lt_two.trans_le (logCost_ge _ _)
  have ha := area_unit_pos
  rw [H01_dirichlet_self_eq_norm_gradient_sq,← he] at hg
  rw [← hw] at hn
  have hv := local_energy M hΩ hne s G
  rw [← restricted_sq] at hv
  rcases (sq_nonneg ‖H01_gradient Ω G‖).eq_or_lt with hx|hx
  · rw [← hx]
    unfold energyCost
    positivity
  apply le_of_mul_le_mul_right _ hx
  calc
    _ = inner ℝ w (restrictL2 (cell s) (H01_value Ω G)) *
        inner ℝ w (restrictL2 (cell s) (H01_value Ω G)) := by rw [hg]
    _ ≤ ‖w‖^2 * ‖restrictL2 (cell s) (H01_value Ω G)‖^2 := by
      simpa only [real_inner_self_eq_norm_sq] using
        real_inner_mul_inner_self_le w (restrictL2 (cell s) (H01_value Ω G))
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_left hv (sq_nonneg ‖w‖)).trans
      unfold energyCost
      have h := mul_le_mul_of_nonneg_right hn (show 0 ≤
        32*domainLog Ω*(1+|Real.log M.minDiameter|)*‖H01_gradient Ω G‖^2 by positivity)
      linarith only [h]

theorem residual_contracts (hΩ : Bornology.IsBounded (Ω : Set V)) (G : H01 Ω) :
    ‖H01_gradient Ω (G - meshRitz (by decide) Ω hΩ 1 M G)‖^2 ≤ ‖H01_gradient Ω G‖^2 := by
  let R := meshRitz (by decide) Ω hΩ 1 M G
  have h := CornerV5.orthogonal (by decide) hΩ M G
    ⟨R,(meshRitz_variational (by decide) Ω hΩ 1 M G).1⟩
  change H01_dirichlet Ω (G-R) R = 0 at h
  unfold H01_dirichlet at h
  have h1 := norm_add_sq_real (H01_gradient Ω (G-R)) (H01_gradient Ω R)
  rw [← map_add, sub_add_cancel,h] at h1
  change ‖H01_gradient Ω (G-R)‖^2 ≤ _
  linarith [sq_nonneg ‖H01_gradient Ω R‖]

theorem green_triangle (hΩ : Bornology.IsBounded (Ω : Set V))
    (hne : (Ω : Set V).Nonempty) {κ : ℝ} (hk : M.ShapeBound κ)
    (s : T) {z : V} (hz : z ∈ cell s) :
    ∃ (δ : P) (G : H01 Ω),
      (∀ p : P, (∫ x in cell s, δ x * p x) = p z) ∧
      (∫ x in cell s, |δ x|) ≤ 64 ∧
      diam (cell s)^2 * (∫ x in cell s, (δ x)^2) ≤ (2*κ)^2 * 64 / unitArea ∧
      (∀ v : H01 Ω, H01_dirichlet Ω G v = ∫ x in cell s, δ x * H01_value Ω v x) ∧
      ‖H01_gradient Ω (G - meshRitz (by decide) Ω hΩ 1 M G)‖^2 ≤ ‖H01_gradient Ω G‖^2 ∧
      ‖H01_gradient Ω G‖^2 ≤ energyCost Ω κ * (1+|Real.log M.minDiameter|) := by
  obtain ⟨δ,hδ,h1,h2⟩ := kernel_norm M hk s hz
  obtain ⟨G,hg,_⟩ := green_exists hΩ (simplicialTopCellHull_isCompact _ _) δ
  exact ⟨δ,G,hδ,h1,h2,hg,residual_contracts M hΩ G,energy_bound M hΩ hne s δ h2 G (hg G)⟩

end RitzPk.PlanarV5
