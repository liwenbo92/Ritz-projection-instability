import RitzPk.GreenV5Weak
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

def domainLog (Ω : TopologicalSpace.Opens V) := logCost (diam (closure (Ω : Set V))) 1

theorem triangle_positive (s : T) : 0 < diam (cell s) := by
  have h := (area_pos (simplicialTopCellHull_isCompact _ _) (triangle_interior M s)).trans_le
    (triangle_area_upper M s)
  exact lt_of_le_of_ne diam_nonneg (by intro he; rw [← he] at h; norm_num at h)

theorem local_energy (hΩ : Bornology.IsBounded (Ω : Set V))
    (hne : (Ω : Set V).Nonempty) (s : T) (v : H01 Ω) :
    (∫ x in cell s, H01_value Ω v x ^2) ≤ 32*(domainLog Ω*(1+|Real.log M.minDiameter|))*
      diam (cell s)^2*‖H01_gradient Ω v‖^2 := by
  obtain ⟨z,hz⟩ := (triangle_interior M s).mono interior_subset
  have hK := simplicialTopCellHull_isCompact M.complex s
  have hs : cell s ⊆ closure (Ω : Set V) := by
    rw [← M.carrier_eq]
    exact _root_.Geometry.SimplicialComplex.convexHull_subset_space s.property.1
  have hm : 0 < M.minDiameter := by
    obtain ⟨i,h⟩ := (M.minDiameter_isLeast hne).1
    exact (triangle_positive M i).trans_eq h
  have hR : M.minDiameter ≤ diam (cell s) := (M.minDiameter_isLeast hne).2 (mem_range_self s)
  have hw := log_weight (Ω:=Ω) (a:=z) (by decide) one_pos hm hR (diam_mono hs hΩ.closure)
    (fun x hx => by
      rw [← dist_eq_norm]
      exact dist_le_diam_of_mem hΩ.closure (subset_closure hx) (hs hz))
  have hb : cell s ⊆ closedBall z (diam (cell s)) :=
    fun _ hy => dist_le_diam_of_mem hK.isBounded hy hz
  simpa only [logScale,div_one,domainLog] using hw.local_bound (by decide) hb hK.measurableSet v

theorem kernel_norm {κ : ℝ} (hk : M.ShapeBound κ) (s : T) {z : V} (hz : z ∈ cell s) :
    ∃ δ : P, (∀ p : P, (∫ x in cell s, δ x * p x) = p z) ∧
      (∫ x in cell s, |δ x|) ≤ 64 ∧
      diam (cell s)^2 * (∫ x in cell s, (δ x)^2) ≤ (2*κ)^2 * 64 / unitArea := by
  obtain ⟨δ,g,_,he,hp,hd,h1⟩ := kernel_on_triangle M hk s hz
  have hme := simplicialTopCellHull_measurableSet M.complex s
  have heq (p : V → ℝ → ℝ) : (∫ x in cell s, p x (g x)) =
      ∫ x in cell s, p x (δ x) :=
    setIntegral_congr_fun hme (fun x hx => congrArg (p x) (he hx))
  exact ⟨δ,fun p => (heq (fun x y => y*p x)).symm.trans (hp p),
    (heq (fun _ y => |y|)).symm.trans_le h1,by rw [← heq (fun _ y => y^2)]; exact hd⟩

end RitzPk.PlanarV5
