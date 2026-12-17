import RitzPk.BoundedV5Planar
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace RitzPk.PlanarV5
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Filter Metric InnerProductSpace
open scoped Classical ENNReal Topology Distributions ContDiff
local notation "V" => E 2
local notation "B" => EuclideanSpace.basisFun (Fin 2) ℝ
variable {Ω : TopologicalSpace.Opens V} (M : BoundaryFittedMesh Ω)
local notation "T" => simplicialTopCells M.complex
local notation "cell" => simplicialTopCellHull M.complex
open LocalEnergy Completion
variable (hΩ : Bornology.IsBounded (Ω : Set V))
local notation "F" => simplicialFullPk Ω 1 M.complex
local notation "R" => meshRitz (by decide) Ω hΩ 1 M
local notation "H" => M.maxDiameter
local notation "L" => (1+|Real.log M.minDiameter|)

theorem discrete_squared (hne : (Ω : Set V).Nonempty) {κ : ℝ} (hk : M.ShapeBound κ)
    (w : F) (z : V) (hz : z ∈ Ω) :
    (CornerV5.rep hΩ M w z)^2 ≤ energyCost Ω κ * L * ‖H01_gradient Ω w.val‖^2 := by
  obtain ⟨s,hs⟩ := mem_iUnion.mp (simplicialTopCellHull_cover Ω M.complex M.finite_faces
      M.carrier_eq hz)
  obtain ⟨δ,G,hδ,_,_,hg,_,hb⟩ := green_triangle M hΩ hne hk s hs
  have hz := hs
  have h (w : F) : H01_dirichlet Ω G w.val = CornerV5.rep hΩ M w z := by
    obtain ⟨p,hp⟩ := CornerV5.cell_affine hΩ M w s
    have hv := (CornerV5.rep_exists M w hΩ).choose_spec.2
    rw [hg,hp hz,← hδ p]
    apply integral_congr_ae
    filter_upwards [hv.filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem (μ:=volume) (simplicialTopCellHull_measurableSet M.complex s)] with x hx hy
    change H01_value Ω w.val x = CornerV5.rep hΩ M w x at hx
    rw [hx,hp hy]
  rw [← h w]
  apply le_trans _ (mul_le_mul_of_nonneg_right hb (sq_nonneg _))
  unfold H01_dirichlet
  simpa only [pow_two,real_inner_self_eq_norm_sq] using
    real_inner_mul_inner_self_le (H01_gradient Ω G) (H01_gradient Ω w.val)

theorem projection_squared (hne : (Ω : Set V).Nonempty) {κ : ℝ} (hk : M.ShapeBound κ)
    (u : H01 Ω) :
    (physicalEssentialSup Ω (R u)).toReal ^ 2 ≤ energyCost Ω κ * L * ‖H01_gradient Ω u‖^2 := by
  let w := projected M hΩ u
  have hc : ‖H01_gradient Ω w.val‖^2 ≤ ‖H01_gradient Ω u‖^2 := by
    have he := CornerV5.orthogonal (by decide) hΩ M u w
    change H01_dirichlet Ω (u - w.val) w.val = 0 at he
    unfold H01_dirichlet at he
    have ht := norm_add_sq_real (H01_gradient Ω (u - w.val)) (H01_gradient Ω w.val)
    rw [← map_add,sub_add_cancel,he] at ht
    linarith [sq_nonneg ‖H01_gradient Ω (u - w.val)‖]
  have hn : 0 ≤ energyCost Ω κ * L := by
    have hb : 0 < domainLog Ω := zero_lt_two.trans_le (logCost_ge _ _)
    have ha := area_unit_pos
    unfold energyCost
    positivity
  let t := energyCost Ω κ * L * ‖H01_gradient Ω u‖^2
  have hp : 0 ≤ t := mul_nonneg hn (sq_nonneg _)
  have h : physicalEssentialSup Ω (R u) ≤ ENNReal.ofReal (Real.sqrt t) := by
    rw [physicalEssentialSup,eLpNorm_exponent_top]
    apply eLpNormEssSup_le_of_ae_bound
    apply (ae_restrict_iff' Ω.isOpen.measurableSet).mpr
    filter_upwards [(CornerV5.rep_exists M w hΩ).choose_spec.2] with z he hz
    change H01_value Ω w.val z = CornerV5.rep hΩ M w z at he
    change ‖H01_value Ω w.val z‖ ≤ _
    rw [he,Real.norm_eq_abs]
    exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact
      (discrete_squared M hΩ hne hk w z hz).trans (mul_le_mul_of_nonneg_left hc hn))
  have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at he
  exact (pow_le_pow_left₀ ENNReal.toReal_nonneg he 2).trans_eq (Real.sq_sqrt hp)

end RitzPk.PlanarV5
