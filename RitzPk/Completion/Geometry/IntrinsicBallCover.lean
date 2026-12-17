import RitzPk.Completion.Geometry.IntrinsicConstancy
import RitzPk.Completion.Geometry.HostChartTransport

/-!
# Promoting local constancy to a genuine physical neighborhood

A signed density that vanishes outside the closed cell and stays nonzero
on a reference neighborhood cannot have constant zero on the target ball.
The original inverse sends null subsets of the physical cell to null sets.
Openness of the complement handles every exceptional target point.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Intrinsic
open RitzMain.Analysis.Sobolev MeasureTheory Filter Set Metric
open scoped Distributions Topology

variable {d : ℕ}

theorem chart_ball_of_constant (T : MappedCell d) {L : ℝ}
    (hL : ClosedCellBiLipschitz T L) (x : E d) (hx : x ∈ interior T.refCell)
    {r : ℝ} (hr : 0 < r) (u : E d → ℝ)
    (hin : ∀ᶠ z in 𝓝 x, u (T.forward z) ≠ 0)
    (hout : ∀ y, y ∉ T.cell → u y = 0)
    (hconst : ∃ b : ℝ, ∀ᵐ y ∂volume.restrict (ball (T.forward x) r), u y = b) :
    ball (T.forward x) r ⊆ T.cell := by
  obtain ⟨b,hb⟩ := hconst
  let B := ball (T.forward x) r
  let A := {y | ¬ (y ∈ B → u y = b)}
  have hA : volume A = 0 := ae_iff.mp ((ae_restrict_iff' measurableSet_ball).mp hb)
  have hne : b ≠ 0 := by
    intro hzero
    have hnull := Host.closedCell_inverse_image_null T hL
      (show T.cell ∩ A ⊆ T.cell from inter_subset_left)
      (measure_mono_null inter_subset_right hA)
    have hx' : T.refCell ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp hx
    have hcont : ContinuousAt T.forward x := T.forwardCont.continuousAt hx'
    have hnear : ∀ᶠ z in 𝓝 x, T.forward z ∈ B :=
      hcont.preimage_mem_nhds (ball_mem_nhds _ hr)
    have him : x ∈ interior (T.inverse '' (T.cell ∩ A)) := by
      rw [mem_interior_iff_mem_nhds]
      change ∀ᶠ z in 𝓝 x, z ∈ T.inverse '' (T.cell ∩ A)
      filter_upwards [hx',hin,hnear] with z hz hn hm
      exact ⟨T.forward z,⟨T.mapsForward hz,fun h => hn ((h hm).trans hzero)⟩,T.leftInverse hz⟩
    exact ((isOpen_interior.measure_pos volume ⟨x,him⟩).trans_le (measure_mono interior_subset)).ne' hnull
  intro y hy
  by_contra hy'
  have hp : 0 < volume (B ∩ T.cellᶜ) :=
    (isOpen_ball.inter T.compactCell.isClosed.isOpen_compl).measure_pos volume ⟨y,hy,hy'⟩
  apply hp.ne'
  apply measure_mono_null _ hA
  intro z hz h
  exact hne ((h hz.1).symm.trans (hout z hz.2))

theorem chart_ball_of_test (T : MappedCell d) {L : ℝ}
    (hL : ClosedCellBiLipschitz T L) (x : E d) (hx : x ∈ interior T.refCell)
    {r : ℝ} (hr : 0 < r) (u : E d → ℝ) (hu : Integrable u volume)
    (hin : ∀ᶠ z in 𝓝 x, u (T.forward z) ≠ 0)
    (hout : ∀ y, y ∉ T.cell → u y = 0)
    (hweak : ∀ φ : TestFunction (⟨ball (T.forward x) r,isOpen_ball⟩ :
      TopologicalSpace.Opens (E d)) ℝ ⊤,
      ∀ a : E d, (∫ y, u y * fderiv ℝ (φ : E d → ℝ) y a) = 0) :
    ball (T.forward x) r ⊆ T.cell :=
  chart_ball_of_constant T hL x hx hr u hin hout
    (ae_constant_of_test hr u hu hweak)

end RitzPk.Completion.Geometry.Intrinsic
