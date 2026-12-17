import RitzPk.BoundedV5Representative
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

variable [Nonempty ι] [Fintype ι]
def planarConstant (Ω : TopologicalSpace.Opens V) (κ : ℝ) :=
  1 + |4*rateConstant Ω κ|

theorem planar_rate (hs : P.Sides) (hk : M.ShapeBound κ)
    (u : H01 Ω) (A : MatrixL2 Ω) (ha : WeakHessian u A) (hb : hessianSup A ≠ ⊤) :
    physicalEssentialSup Ω (u-R u) ≤
      ENNReal.ofReal (planarConstant Ω κ * H^2 * L * (hessianSup A).toReal) := by
  obtain ⟨c,f,hf,hv,hz,hd,hl⟩ := P.representative ha hb
  refine (rate P M hΩ hs hk hf hz u hv hd hl).trans (ENNReal.ofReal_le_ofReal ?_)
  have hC : 4*rateConstant Ω κ ≤ planarConstant Ω κ := by
    unfold planarConstant
    linarith [le_abs_self (4*rateConstant Ω κ)]
  have h0 : 0 ≤ L := by positivity
  have hm := mul_le_mul_of_nonneg_right hC (show 0 ≤ H^2 * L * (hessianSup A).toReal by positivity)
  push_cast
  change rateConstant Ω κ * H^2 * L * (4 * (hessianSup A).toReal) ≤ _
  linarith only [hm]

/-- The constant is chosen before the triangulation, the data and the weak Hessian. -/
theorem appendix_A1 (hs : P.Sides) (κ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : BoundaryFittedMesh Ω), N.ShapeBound κ →
      ∀ (u : H01 Ω) (A : MatrixL2 Ω), WeakHessian u A → hessianSup A ≠ ⊤ →
      physicalEssentialSup Ω (u - meshRitz (by decide) Ω
        (P.compact.isBounded.subset subset_closure) 1 N u) ≤
        ENNReal.ofReal (C * N.maxDiameter^2 * (1+|Real.log N.minDiameter|) *
          (hessianSup A).toReal) := by
  exact ⟨planarConstant Ω κ,by unfold planarConstant; positivity,fun N hN =>
    planar_rate P N (P.compact.isBounded.subset subset_closure) hs hN⟩

theorem appendix_A1_area (hs : P.Sides) (κ : ℝ) {c : ℝ} (hc : 0 < c) (α : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : BoundaryFittedMesh Ω), N.ShapeBound κ →
      (∀ t : simplicialTopCells N.complex,
        c*N.maxDiameter^α ≤ volume.real (simplicialTopCellHull N.complex t)) →
      ∀ (u : H01 Ω) (A : MatrixL2 Ω), WeakHessian u A → hessianSup A ≠ ⊤ →
      physicalEssentialSup Ω (u - meshRitz (by decide) Ω
        (P.compact.isBounded.subset subset_closure) 1 N u) ≤
        ENNReal.ofReal (C * N.maxDiameter^2 * (1+|Real.log N.maxDiameter|) *
          (hessianSup A).toReal) := by
  obtain ⟨C,hC,h⟩ := appendix_A1 P hs κ
  refine ⟨C*areaConstant c α,by unfold areaConstant; positivity,?_⟩
  intro N hN harea u A ha hb
  refine (h N hN u A ha hb).trans (ENNReal.ofReal_le_ofReal ?_)
  have he := area_log N hc P.nonempty harea
  have hm := mul_le_mul_of_nonneg_left he
    (show 0 ≤ C * N.maxDiameter^2 * (hessianSup A).toReal by positivity)
  linarith only [hm]

end Assembly

end RitzPk.PlanarV5.Regular
