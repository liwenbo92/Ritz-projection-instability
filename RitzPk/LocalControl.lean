import RitzPk.LocalLog
import RitzPk.Completion.Geometry.FixedChartBounds
import RitzPk.MappedSequence

/-!
# The physical mesh hypotheses for the energy barriers
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.LocalEnergy
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter Metric InnerProductSpace
open scoped ENNReal Distributions Topology
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

open RitzPk.Completion RitzPk.Completion.Geometry.FixedChart
variable {k : ℕ} {M : MappedMesh Ω} {c : ℝ}

/-- One fixed reference simplex and uniformly controlled inverse derivatives.
The bi-Lipschitz constant is allowed to vary from cell to cell. -/
structure InverseOnly (M : MappedMesh Ω)
    (q : AffineBasis (Fin (d+1)) ℝ (E d)) (L : ℝ) : Prop where
  reference : ∀ i, (M.T i).refCell = affineBasisHull q
  individual : ∀ i, ∃ B : ℝ, ClosedCellBiLipschitz (M.T i) B
  inverse : ∀ i, ∀ᵐ x ∂volume.restrict (M.T i).cell,
    diam (M.T i).cell * ‖fderiv ℝ (M.T i).inverse x‖ ≤ L

def LocalBound (M : MappedMesh Ω) (k : ℕ) (c : ℝ) : Prop :=
  ∀ (i : Fin M.n) (v : H01 Ω), v ∈ (M.pkStage k).V →
  ∀ᵐ x ∂volume.restrict (M.T i).cell,
    (H01_value Ω v x)^2 * (diam (M.T i).cell)^d ≤
      c * ∫ y in (M.T i).cell, (H01_value Ω v y)^2

theorem cell_in_closure (M : MappedMesh Ω) (i : Fin M.n) :
    (M.T i).cell ⊆ closure (Ω : Set (E d)) := by
  rw [M.cover]
  exact subset_iUnion (fun j => (M.T j).cell) i

theorem cell_ball (M : MappedMesh Ω) (i : Fin M.n) :
    ∃ a ∈ closure (Ω : Set (E d)), (M.T i).cell ⊆ closedBall a (diam (M.T i).cell) := by
  obtain ⟨a,ha⟩ := M.interiorsNonempty i
  have h := interior_subset ha
  refine ⟨a,cell_in_closure M i h,fun x hx => ?_⟩
  exact mem_closedBall.mpr (dist_le_diam_of_mem (M.T i).compactCell.isBounded hx h)

theorem on_cells (M : MappedMesh Ω) (v : H01 Ω) {z : ℝ}
    (hz : 0 ≤ z)
    (h : ∀ i, ∀ᵐ x ∂volume.restrict (M.T i).cell, (H01_value Ω v x)^2 ≤ z^2) :
    physicalEssentialSup Ω v ≠ ⊤ ∧ (physicalEssentialSup Ω v).toReal ≤ z := by
  have he : physicalEssentialSup Ω v ≤ ENNReal.ofReal z := by
    rw [physicalEssentialSup,eLpNorm_exponent_top]
    apply eLpNormEssSup_le_of_ae_bound
    have h' : ∀ᵐ x ∂volume, ∀ i, x ∈ (M.T i).cell → (H01_value Ω v x)^2 ≤ z^2 :=
      ae_all_iff.mpr fun i => (ae_restrict_iff' (M.T i).compactCell.measurableSet).mp (h i)
    apply (ae_restrict_iff' Ω.isOpen.measurableSet).mpr
    filter_upwards [h', M.ae_cover] with x hx hm hxΩ
    obtain ⟨i,hi⟩ := hm hxΩ
    rw [Real.norm_eq_abs]
    exact le_of_sq_le_sq (by rw [sq_abs]; exact hx i hi) hz
  exact ⟨(he.trans_lt ENNReal.ofReal_lt_top).ne,by
    simpa only [ENNReal.toReal_ofReal hz] using ENNReal.toReal_mono ENNReal.ofReal_ne_top he⟩

theorem contraction (hd : 2 ≤ d) (k : ℕ) (M : MappedMesh Ω) (u : H01 Ω) :
    ‖H01_gradient Ω (mappedRitz hd k M u)‖ ≤ ‖H01_gradient Ω u‖ := by
  letI := fullMappedP_finite Ω (fun _ => k) M.T M.ae_cover
  exact finiteTrialRitz_gradient_norm_le Ω (fullMappedP Ω (fun _ => k) M.T) hd M.bounded u

theorem contraction_sub (hd : 2 ≤ d) (M : MappedMesh Ω) (u v : H01 Ω)
    (hv : v ∈ (M.pkStage k).V) :
    ‖H01_gradient Ω (mappedRitz hd k M u - v)‖ ≤ ‖H01_gradient Ω (u-v)‖ := by
  letI := fullMappedP_finite Ω (fun _ => k) M.T M.ae_cover
  have he : mappedRitz hd k M v = v :=
    finiteTrialRitz_eq_self Ω (fullMappedP Ω (fun _ => k) M.T) hd M.bounded v hv
  simpa only [map_sub,he] using contraction hd k M (u-v)

end RitzPk.LocalEnergy
