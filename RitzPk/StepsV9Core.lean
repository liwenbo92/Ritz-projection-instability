import RitzPk.StepsV9Base
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace RitzPk.FitV9.Tube.Steps
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry Set Metric Filter
open Completion Geometry.Staircase
open scoped Classical Topology NNReal
variable {d : ℕ} {O : TopologicalSpace.Opens (E d)}

variable {M : BoundaryFittedMesh O} {s t : Finset (E d)}
variable {r h : ℝ} {i j : ℕ}

def Protected (M : BoundaryFittedMesh O) :=
  ∃ s, simplicialTopCellHull M.complex s ⊆ (O : Set (E d))

theorem protect {M : BoundaryFittedMesh O} (H : AffineHierarchy O M)
    (hne : (O : Set (E d)).Nonempty) : ∀ᶠ m in atTop, Protected (H.mesh m) := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨r,hr,hb⟩ := isOpen_iff.mp O.isOpen x hx
  have ha : ∀ᶠ m in atTop, H.b * dyadic m < r :=
    (dyadic_tendsto_zero.const_mul H.b).eventually (gt_mem_nhds (by rwa [mul_zero]))
  filter_upwards [ha] with m hm
  have h : x ∈ (H.mesh m).complex.space := by
    rw [(H.mesh m).carrier_eq]
    exact subset_closure hx
  obtain ⟨s,hs,hxs⟩ := _root_.Geometry.SimplicialComplex.mem_space_iff.mp h
  obtain ⟨t,ht⟩ := face_in_topCell (H.mesh m) hs
  have hc : x ∈ simplicialTopCellHull (H.mesh m).complex t :=
    convexHull_mono (show (s : Set (E d)) ⊆ (t.val : Set (E d)) from ht) hxs
  refine ⟨t,fun y hy => hb (mem_ball.mpr ?_)⟩
  exact lt_of_le_of_lt (dist_le_diam_of_mem (t.val.finite_toSet.isCompact_convexHull ℝ).isBounded
    hy hc) ((H.diameter m t).2.trans_lt hm)

end RitzPk.FitV9.Tube.Steps
end
