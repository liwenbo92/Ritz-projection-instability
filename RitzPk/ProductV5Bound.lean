import RitzPk.ProductV5Limit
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

def momentConstant (Ω : TopologicalSpace.Opens V) (κ : ℝ) :=
  let a := energyCost Ω κ
  let c := (2*κ)^2*64/unitArea
  (16*(27*κ^2*a) + 3*a + 55296*κ^2*(6*c+97*a+27*κ^2*a))/6

variable [Nonempty ι] [Fintype ι]

theorem moment_bound (hs : P.Sides) (hk : M.ShapeBound κ) :
    MomentBound M hΩ (momentConstant Ω κ) := by
  intro s z hz ho δ G hd hg
  obtain ⟨g,hu,hg'⟩ := actual_rhs M s δ G hg hz
  have hw := weak_moment P M hΩ hs hk ho hu
  obtain ⟨p,hp,_,hn⟩ := kernel_norm M hk s hz
  have he : p = δ := by
    apply gram_injective (simplicialTopCellHull_isCompact _ s) (convex_convexHull ℝ _)
      (triangle_interior M s)
    exact LinearMap.ext fun q => (hp q).trans (hd q).symm
  subst p
  have hE := energy_bound M hΩ P.nonempty s δ hn G (hg G)
  obtain ⟨_,hR,hv⟩ := green_estimates P M hΩ hs hk s hz δ G hd hg
  have hC : 0 ≤ (2*κ)^2 * 64 / unitArea := div_nonneg (by positivity) area_unit_pos.le
  have hc := (hg'.trans hn).trans (le_mul_of_one_le_right hC
    (show 1 ≤ L by simp))
  have hA := add_le_add (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 16))
    (mul_le_mul_of_nonneg_left hR (show 0 ≤ 3*H^2 by positivity))
  have hb := add_le_add (add_le_add (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 6))
    (mul_le_mul_of_nonneg_left hE (by norm_num : (0:ℝ) ≤ 96))) hR
  have hB := mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hb (sq_nonneg H)) hv) (show 0 ≤ 55296*κ^2 by positivity)
  dsimp only at hw
  unfold momentConstant
  dsimp only
  linarith only [hw,hA,hB]

def rateConstant (Ω : TopologicalSpace.Opens V) (κ : ℝ) :=
  65+(momentConstant Ω κ+energyCost Ω κ+diskCost Ω)/2*(3*κ)

theorem rate (hs : P.Sides) (hk : M.ShapeBound κ) {D₀ L₀ : NNReal}
    (hf : LipschitzWith L₀ f) (hz : ∀ x ∉ Ω, f x = 0)
    (u : H01 Ω) (hu : H01_value Ω u =ᵐ[volume] f)
    (hd : ∀ x ∈ Ω, DifferentiableAt ℝ f x)
    (hl : LipschitzOnWith D₀ (fderiv ℝ f) Ω) :
    physicalEssentialSup Ω (u - R u) ≤
      ENNReal.ofReal (rateConstant Ω κ * H^2 * L * (D₀:ℝ)) :=
  rate_from_moment M hΩ P.nonempty P.inside_convex hf hz u hu hd hl hk (moment_bound P M hΩ hs hk)

end Assembly

end RitzPk.PlanarV5.Regular
