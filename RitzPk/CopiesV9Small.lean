import RitzPk.CopiesV9Point
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace RitzPk.PlanarV5.Copies
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Filter Metric InnerProductSpace
open scoped Classical ENNReal Topology Distributions ContDiff
local notation "V" => E 2
open Completion
variable {Ω : TopologicalSpace.Opens V} {G : PhysicalFrameGeometry 2}

theorem smallest (φ : TestFunction G.parent ℝ ⊤) (hφ : ∀ z, 0 ≤ φ z)
    (h₁ : ∃ x, φ x = 1) (i : Fin G.count) :
    ∃ C : ℝ, 0 < C ∧ ∀ (J : ℕ) (t : V) (s : ℝ), 0 < s →
      ∀ {D : TopologicalSpace.Opens V} (w : TestFunction D ℝ ⊤),
      Placed t φ J s w → 1 ≤ maxHessian w * (s * (G.child i).ratio^J * C)^2 := by
  obtain ⟨x,hx⟩ := h₁
  have hx' : x ∈ (G.parent : Set V) :=
    φ.tsupport_subset (subset_tsupport _ (by exact show φ x ≠ 0 from by rw [hx]; exact one_ne_zero))
  obtain ⟨y,hy⟩ := bounded_open_frontier_nonempty (by decide : 0 < 2) G.parent
    (G.outerBounded.subset (subset_closure.trans G.parentCompactInOuter)) G.parentNonempty
  have hy' : y ∉ (G.parent : Set V) := by
    simpa [G.parent.isOpen.interior_eq] using hy.2
  have hz : φ y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hy' (φ.tsupport_subset h))
  refine ⟨dist x y,dist_pos.mpr (fun he => hy' (he ▸ hx')),?_⟩
  intro J t s hs D w hw
  let u : Word (Fin G.count) J := fun _ => i
  have hw' (z : V) : 0 ≤ w z := by
    have h := hw (s⁻¹ • (z-t))
    rw [smul_inv_smul₀ hs.ne',add_sub_cancel] at h
    exact (positive φ hφ J _).trans h.ge
  have hp := (hw _).trans ((point φ J u (subset_closure hx')).trans hx)
  have hq := (hw _).trans ((point φ J u (frontier_subset_closure hy)).trans hz)
  have hl := lower w hw' hp hq
  rw [dist_add_left,dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hs,← dist_eq_norm,
    wordMap_dist] at hl
  simpa [wordWeight,u,mul_assoc] using hl

end RitzPk.PlanarV5.Copies
end
