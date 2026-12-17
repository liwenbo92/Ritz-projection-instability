import RitzPk.GreenV5Bounds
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

variable (hΩ : Bornology.IsBounded (Ω : Set V))
local notation "F" => simplicialFullPk Ω 1 M.complex
local notation "R" => meshRitz (by decide) Ω hΩ 1 M
local notation "a" => H01_dirichlet Ω

def L1Green (J : ℝ) : Prop :=
  ∀ (s : T) (z : V), z ∈ cell s → z ∈ Ω → ∀ (δ : P) (G : H01 Ω),
    (∀ p : P, (∫ x in cell s, δ x * p x) = p z) →
    (∀ w : H01 Ω, a G w = ∫ x in cell s, δ x * H01_value Ω w x) →
    (∫ x in (Ω : Set V), ‖H01_gradient Ω (G-R G) x‖) ≤ J

theorem estimated_error (hne : (Ω : Set V).Nonempty) {κ : ℝ} (hk : M.ShapeBound κ)
    (u : H01 Ω) (I : F) {A B J : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hi : ∀ᵐ x ∂volume, |H01_value Ω (I.val-u) x| ≤ A)
    (hd : ∀ᵐ x ∂volume.restrict (Ω : Set V), ‖H01_gradient Ω (u-I.val) x‖ ≤ B)
    (hl : L1Green M hΩ J) :
    physicalEssentialSup Ω (u-R u) ≤ ENNReal.ofReal (65*A+J*B) := by
  have h (z : V) (hz : z ∈ Ω) :
      |CornerV5.rep hΩ M I z - CornerV5.rep hΩ M (projected M hΩ u) z| ≤ 64*A+J*B := by
    obtain ⟨s,hs⟩ := mem_iUnion.mp (simplicialTopCellHull_cover Ω M.complex M.finite_faces
      M.carrier_eq hz)
    obtain ⟨δ,G,hδ,h1,_,hg,_⟩ := green_triangle M hΩ hne hk s hs
    rw [point_identity M hΩ s hs δ G hδ hg u I]
    apply (abs_add_le _ _).trans
    exact add_le_add (kernel_le M s δ _ ha h1 hi) ((pairing_le hΩ _ _ hd).trans
      (mul_le_mul_of_nonneg_right (hl s z hs hz δ G hδ hg) hb))
  have hi' := (CornerV5.rep_exists M I hΩ).choose_spec.2
  have hr := (CornerV5.rep_exists M (projected M hΩ u) hΩ).choose_spec.2
  rw [physicalEssentialSup,eLpNorm_exponent_top]
  apply eLpNormEssSup_le_of_ae_bound
  have he : ∀ᵐ x ∂volume, x ∈ Ω → ‖H01_value Ω (u-R u) x‖ ≤ 65*A+J*B := by
    rw [map_sub]
    filter_upwards [hi,hi',hr,Lp.coeFn_sub (H01_value Ω u) (H01_value Ω (R u)),
      Lp.coeFn_sub (H01_value Ω I.val) (H01_value Ω u)] with x hx hix hrx h1 h2 hΩx
    change H01_value Ω I.val x = CornerV5.rep hΩ M I x at hix
    rw [map_sub,h2,Pi.sub_apply,hix] at hx
    change H01_value Ω (R u) x = CornerV5.rep hΩ M (projected M hΩ u) x at hrx
    rw [h1,Pi.sub_apply,hrx,Real.norm_eq_abs]
    have hh := h x hΩx
    rw [abs_le] at hx hh ⊢
    constructor <;> linarith
  exact (ae_restrict_iff' Ω.isOpen.measurableSet).mpr he

end RitzPk.PlanarV5
