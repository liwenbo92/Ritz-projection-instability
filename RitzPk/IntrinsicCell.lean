import RitzPk.IntrinsicData
import RitzPk.Completion.Geometry.SuppliedFamilyInteriorHosts

/-!
# The chosen nodal value and gradient almost everywhere on a cell
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.IntrinsicApproximation
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open RitzMain.Geometry.AffineInterpolation Set Metric MeasureTheory Filter
open Public CompatibleNodal Geometry.ExceptionalClusters
open scoped Classical BigOperators NNReal ENNReal Distributions Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- This identity also holds for arbitrary nodal data. No continuity
across a face is inferred for such data. -/
theorem interior_value (R : Frame Ω) (f : E d → ℝ) (i : Fin R.mesh.n) :
    EqOn (interpolant R.mesh f) (piece R.mesh f i) (interior (R.mesh.T i).cell) := by
  intro x hx
  unfold interpolant
  split_ifs with h
  · have he : h.choose = i := by
      by_contra hne
      have hz := h.choose_spec
      rw [← Geometry.SuppliedFamily.original_cell_closure_interior_image R.mesh h.choose] at hz
      obtain ⟨y,hy,z,hz',rfl⟩ := mem_closure_iff.mp hz (interior (R.mesh.T i).cell)
        isOpen_interior hx
      exact Geometry.FixedChart.referenceInterior_misses_other R.mesh R.faceToFace h.choose i hne
        hz' (interior_subset hy)
    rw [he]
  · exact (h ⟨i,interior_subset hx⟩).elim

theorem cell_frontier_null (R : Frame Ω) (i : Fin R.mesh.n) :
    volume (frontier (R.mesh.T i).cell) = 0 := by
  have hL := R.chartBiLipschitz i
  have hLip : LipschitzOnWith ⟨R.chartBound i, hL.1.le⟩
      (R.mesh.T i).forward (R.mesh.T i).refCell := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    exact (hL.2 x hx y hy).2
  have hconvex : Convex ℝ (R.mesh.T i).refCell := by
    rw [R.mesh.refSimplex i]
    exact convex_convexHull ℝ _
  have hRefNull : volume (frontier (R.mesh.T i).refCell) = 0 :=
    hconvex.addHaar_frontier volume
  have hRefSub : frontier (R.mesh.T i).refCell ⊆ (R.mesh.T i).refCell :=
    frontier_subset_closure.trans_eq (Geometry.Host.chart_ref_compact (R.mesh.T i)).isClosed.closure_eq
  have hb : frontier (R.mesh.T i).cell ⊆
      (R.mesh.T i).forward '' frontier (R.mesh.T i).refCell := by
    intro x hx
    rw [frontier,(R.mesh.T i).compactCell.isClosed.closure_eq] at hx
    have hmap := Geometry.Intrinsic.maps_reference_interior R.dim (R.mesh.T i) hL hconvex
    refine ⟨(R.mesh.T i).inverse x,?_,(R.mesh.T i).rightInverse hx.1⟩
    rw [frontier,(Geometry.Host.chart_ref_compact (R.mesh.T i)).isClosed.closure_eq]
    refine ⟨(R.mesh.T i).mapsInverse hx.1,fun hi => hx.2 ?_⟩
    simpa only [(R.mesh.T i).rightInverse hx.1] using hmap hi
  exact measure_mono_null hb
    (Geometry.Host.chart_image_null (R.mesh.T i) hLip hRefSub hRefNull)

theorem ae_cell_interior (R : Frame Ω) (i : Fin R.mesh.n) :
    ∀ᵐ x ∂volume.restrict (R.mesh.T i).cell, x ∈ interior (R.mesh.T i).cell := by
  apply (ae_restrict_iff' (R.mesh.T i).compactCell.measurableSet).mpr
  filter_upwards [interior_ae_eq_of_null_frontier (cell_frontier_null R i)] with x hx hcell
  exact Eq.mpr hx hcell

theorem physicalOnAffine (R : Frame Ω) (i : Fin R.mesh.n) (ha : R.mesh.WholeMapAffine i)
    (f : E d → ℝ) {x : E d} (hx : x ∈ interior (R.mesh.T i).cell) :
    interpolant R.mesh f =ᶠ[𝓝 x] IntrinsicNodal.piece R.mesh f i :=
  Filter.mem_of_superset (isOpen_interior.mem_nhds hx) (fun _ hy =>
    (interior_value R f i hy).trans (piece_eq_physical R.mesh f i ha (interior_subset hy)))

theorem interior_nodes (R : Frame Ω) (i : Fin R.mesh.n) (f g : E d → ℝ)
    (h : ∀ a, f (physicalVertex R.mesh i a) = g (physicalVertex R.mesh i a)) {x : E d}
    (hx : x ∈ interior (R.mesh.T i).cell) :
    interpolant R.mesh f =ᶠ[𝓝 x] interpolant R.mesh g := by
  have he : f ∘ physicalVertex R.mesh i=g ∘ physicalVertex R.mesh i := funext h
  filter_upwards [isOpen_interior.mem_nhds hx] with y hy
  rw [interior_value R f i hy,interior_value R g i hy]
  simp only [piece,referencePiece,he]

theorem gradient_zero (R : Frame Ω) (g : E d → ℝ)
    (i : Fin R.mesh.n) (z : ℝ) (hz : ∀ a, g (physicalVertex R.mesh i a) = z) :
    ∀ᵐ x ∂volume.restrict (R.mesh.T i).cell, gradient (interpolant R.mesh g) x=0 := by
  have he : referencePiece R.mesh g i=AffineMap.const ℝ (E d) z := by
    exact (nodal_unique (referenceBasis R.mesh i) (g ∘ physicalVertex R.mesh i)
      (AffineMap.const ℝ (E d) z) (fun a => (hz a).symm)).symm
  filter_upwards [ae_cell_interior R i] with x hx
  have hloc : interpolant R.mesh g =ᶠ[𝓝 x] (fun _ => z) := by
    filter_upwards [isOpen_interior.mem_nhds hx] with y hy
    rw [interior_value R g i hy]
    simp only [piece,Function.comp_apply,he,AffineMap.const_apply]
  rw [gradient, hloc.fderiv_eq, (hasFDerivAt_const z x).fderiv, map_zero]

end RitzPk.Completion.IntrinsicApproximation
