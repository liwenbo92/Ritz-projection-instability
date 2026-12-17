import RitzPk.AssembleV5Approx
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

variable [Fintype ι] [Nonempty ι]
theorem dual (hs : P.Sides) (hk : M.ShapeBound κ) (G : H01 Ω) :
    ‖H01_value Ω (G-R G)‖^2 ≤ 27*κ^2*H^2*‖H01_gradient Ω (G-R G)‖^2 := by
  let e := G-R G
  let g := restrictL2 (Ω : Set V) (H01_value Ω e)
  have hn : ‖g‖ = ‖H01_value Ω e‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← value_sq,← restricted_sq]
  obtain ⟨v,hv,_⟩ := P.solve g
  have he : ‖H01_value Ω e‖^2 = H01_dirichlet Ω e v := by
    rw [show H01_dirichlet Ω e v = H01_dirichlet Ω v e from real_inner_comm _ _,
      (solves_iff v g).mp hv e,← value_sq]
    apply integral_congr_ae
    filter_upwards [restrictL2_coeFn (Ω : Set V) (H01_value Ω e)] with x hx
    rw [pow_two]
    unfold g
    rw [hx]
  have hi := ritz_approx P M hΩ hs hk hv
  rw [hn] at hi
  let w : F := ⟨R v,(meshRitz_variational (by decide) Ω hΩ 1 M v).1⟩
  have hl := energy_duality (by decide) hΩ M G v w he hi (by positivity)
  have h := pow_le_pow_left₀ (norm_nonneg _) hl 2
  rwa [mul_pow,Real.sq_sqrt (by positivity)] at h

end Assembly

end RitzPk.PlanarV5.Regular
