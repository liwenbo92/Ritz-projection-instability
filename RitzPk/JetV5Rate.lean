import RitzPk.JetV5Interpolate
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import RitzMain.Realization.PhysicalMeshInterpolationError
import RitzPk.MomentV5Residual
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

open AffineInterpolation CornerV5
open scoped NNReal
variable {D : ℝ≥0} {f : V → ℝ} {κ : ℝ}

def MomentBound (W : ℝ) : Prop :=
  ∀ (s : T) (z : V), z ∈ cell s → z ∈ Ω → ∀ (δ : P) (G : H01 Ω),
    (∀ p : P, (∫ x in cell s, δ x * p x) = p z) →
    (∀ w : H01 Ω, H01_dirichlet Ω G w = ∫ x in cell s, δ x * H01_value Ω w x) →
    moment (G - R G) z ≤ W*H^2*L

theorem rate_from_moment (hne : (Ω : Set V).Nonempty)
    (hc : Convex ℝ (Ω : Set V)) {L₀ : ℝ≥0} (hf : LipschitzWith L₀ f)
    (hz : ∀ x ∉ Ω, f x = 0) (u : H01 Ω) (hu : H01_value Ω u =ᵐ[volume] f)
    (hd : ∀ x ∈ Ω, DifferentiableAt ℝ f x)
    (hl : LipschitzOnWith D (fderiv ℝ f) Ω) (hk : M.ShapeBound κ)
    {W : ℝ} (hw : MomentBound M hΩ W) :
    physicalEssentialSup Ω (u - R u) ≤
      ENNReal.ofReal ((65+(W+energyCost Ω κ+diskCost Ω)/2*(3*κ))*H^2*L*(D:ℝ)) := by
  obtain ⟨I,_,hi,hg⟩ := interpolate M hΩ hc hf hz u hu hd hl hk
  obtain ⟨hm,hh,_⟩ := max_bounds M hΩ hne
  obtain ⟨s,hs⟩ := (M.minDiameter_isLeast hne).1
  have hk' : 0 ≤ κ := (div_nonneg diam_nonneg (hk s).1.le).trans (hk s).2
  have hj : L1Green M hΩ ((W+energyCost Ω κ+diskCost Ω)/2*H*L) := by
    intro t z ht hz' δ G hδ hG
    apply le_of_mul_le_mul_left _ (mul_pos zero_lt_two (hm.trans_le hh))
    linarith only [green_moment M hΩ hne hk t ht hz' δ G hδ hG,hw t z ht hz' δ G hδ hG]
  simpa only [mul_one,one_mul] using rate_of_green M hΩ hne hk u I (A:=1) (B:=3*κ)
    (J:=(W+energyCost Ω κ+diskCost Ω)/2) zero_le_one (by positivity) D.coe_nonneg
    (by simpa only [one_mul] using hi) hg hj

end RitzPk.PlanarV5
