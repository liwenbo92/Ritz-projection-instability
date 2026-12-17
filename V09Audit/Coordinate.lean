import RitzPk.LocalDefect
import RitzPk.HostV9Metric
noncomputable section
set_option autoImplicit false
namespace RitzPk.LocalDefect
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Filter
open Completion Completion.Public
open scoped Topology
variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)}

theorem proposition_E1 (hd : 2 ≤ d) (hk : 1 ≤ k) (B : ℕ → FixedRealization Ω)
    (A : AffineBasis (Fin (d+1)) ℝ (E d))
    (hs : ∀ j i, ((B j).mesh.T i).refCell = affineBasisHull A)
    (fine : Fine B) (neighbors : NeighborControl B) :
    let I := canonical B k hk
    (InverseControl B →
      (Approximates B k ↔ Consistent B k I) ∧ (RitzConverges B k hd ↔ Consistent B k I)) ∧
    (GlobalInverse B →
      (Approximates B k ↔ Tendsto (fun j => (I j).coordinateDefectSquared (Ω : Set (E d)))
        atTop (𝓝 0))) := by
  letI : NeZero d := ⟨by omega⟩
  have hR : ReferenceGeometry B := by
    refine ⟨physicalInradius (affineBasisHull A),Metric.diam (affineBasisHull A)+1,
      physicalInradius_pos_of_nonempty_interior (affineBasisHull_isCompact A).isBounded
        (affineBasisHull_interior_nonempty A),by positivity,?_⟩
    intro j i
    rw [hs j i]
    exact ⟨le_rfl,le_add_of_nonneg_right one_pos.le⟩
  intro I
  exact ⟨fun h => ⟨M14_inverse_neighbor hd k hk B fine hR h neighbors I,
    M14_ritz_iff hd k hk B fine hR h neighbors I⟩,
    fun h => M14_global_inverse_neighbor hd k hk B fine hR h neighbors I⟩
end RitzPk.LocalDefect
end
