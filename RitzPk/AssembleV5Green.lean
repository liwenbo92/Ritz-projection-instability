import RitzPk.AssembleV5Dual
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace RitzPk.PlanarV5.Regular
open RitzMain.Analysis.Sobolev Set Filter MeasureTheory Metric InnerProductSpace
open scoped Classical Topology Distributions ContDiff ENNReal
local notation "V" => E 2
local notation "B" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => RitzPk.directional
local notation "lap" => RitzPk.polynomialLaplacian
variable {Ω : TopologicalSpace.Opens V} {f g : V → ℝ} {x : V}

open RitzMain.Geometry AffineInterpolation CornerV5 LocalEnergy Completion Polygon
namespace Assembly
variable {ι : Type} (P : Polygon Ω ι) (M : BoundaryFittedMesh Ω)
variable (hΩ : Bornology.IsBounded (Ω : Set V)) {κ : ℝ}
local notation "T" => simplicialTopCells M.complex
local notation "cell" => simplicialTopCellHull M.complex
local notation "F" => simplicialFullPk Ω 1 M.complex
local notation "R" => meshRitz (by decide) Ω hΩ 1 M
local notation "H" => M.maxDiameter
local notation "L" => (1+|Real.log M.minDiameter|)
local notation "μ" => volume.restrict (Ω : Set V)
local notation "Aff" => V →ᵃ[ℝ] ℝ

theorem actual_rhs (s : T) (δ : Aff) (G : H01 Ω)
    (hg : ∀ w : H01 Ω, H01_dirichlet Ω G w = ∫ x in cell s, δ x * H01_value Ω w x)
    {z : V} (hz : z ∈ cell s) :
    ∃ g : Lp ℝ 2 μ, Solves G g ∧
      (∫ x in (Ω : Set V), ‖x-z‖^2 * (g x)^2) ≤
        diam (cell s)^2 * (∫ x in cell s, (δ x)^2) := by
  have hc := simplicialTopCellHull_isCompact M.complex s
  have hm := hc.measurableSet
  have hδ := δ.continuous_of_finiteDimensional
  have hp : MemLp ((cell s).indicator δ) 2 volume :=
    (memLp_indicator_iff_restrict hm).mpr
      ((memLp_two_iff_integrable_sq hδ.aestronglyMeasurable).mpr
        ((hδ.pow 2).continuousOn.integrableOn_compact hc))
  have hi := hp.restrict (Ω : Set V)
  refine ⟨hi.toLp _,(solves_iff _ _).mpr ?_,?_⟩
  · intro v
    rw [hg,← cell_indicator M s]
    apply integral_congr_ae
    filter_upwards [hi.coeFn_toLp] with x hx
    rw [hx]
    by_cases h : x ∈ cell s <;> simp [h]
  have he : (∫ x in (Ω : Set V), ‖x-z‖^2 * (hi.toLp _ x)^2) =
      ∫ x in cell s, ‖x-z‖^2 * (δ x)^2 := by
    rw [← cell_indicator M s]
    apply integral_congr_ae
    filter_upwards [hi.coeFn_toLp] with x hx
    rw [hx]
    by_cases h : x ∈ cell s <;> simp [h]
  rw [he,← integral_const_mul]
  apply setIntegral_mono_on
    (ContinuousOn.integrableOn_compact hc (by fun_prop))
    (ContinuousOn.integrableOn_compact hc (by fun_prop)) hm
  intro x hx
  rw [← dist_eq_norm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ dist_nonneg
    (dist_le_diam_of_mem hc.isBounded hx hz) 2) (sq_nonneg _)

variable [Fintype ι] [Nonempty ι]
theorem green_estimates (hs : P.Sides) (hk : M.ShapeBound κ) (s : T) {z : V}
    (hz : z ∈ cell s) (δ : Aff) (G : H01 Ω)
    (hd : ∀ p : Aff, (∫ x in cell s, δ x * p x) = p z)
    (hg : ∀ w : H01 Ω, H01_dirichlet Ω G w = ∫ x in cell s, δ x * H01_value Ω w x) :
    (∃ A : MatrixL2 Ω, WeakHessian G A ∧
      radialH A z ≤ 6*((2*κ)^2 * 64 / unitArea) + 96*energyCost Ω κ * L) ∧
    ‖H01_gradient Ω (G-R G)‖^2 ≤ energyCost Ω κ * L ∧
    ‖H01_value Ω (G-R G)‖^2 ≤ 27*κ^2*H^2 * (energyCost Ω κ * L) := by
  obtain ⟨p,hp,_,hn⟩ := kernel_norm M hk s hz
  have he : p = δ := by
    apply gram_injective (simplicialTopCellHull_isCompact _ s) (convex_convexHull ℝ _)
      (triangle_interior M s)
    exact LinearMap.ext fun q => (hp q).trans (hd q).symm
  subst p
  have hE := energy_bound M hΩ P.nonempty s δ hn G (hg G)
  have hR := (residual_contracts M hΩ G).trans hE
  refine ⟨?_,hR,(dual P M hΩ hs hk G).trans (mul_le_mul_of_nonneg_left hR (by positivity))⟩
  obtain ⟨g,hu,hb⟩ := actual_rhs M s δ G hg hz
  obtain ⟨A,ha,_,hw⟩ := P.weighted_solution hs hu
  refine ⟨A,ha,?_⟩
  linarith only [hw z,hb,hn,hE]

end Assembly

end RitzPk.PlanarV5.Regular
