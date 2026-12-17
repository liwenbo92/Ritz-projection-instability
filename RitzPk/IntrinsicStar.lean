import RitzPk.IntrinsicVertex

/-!
# Assigned cluster values coincide on all contacts of a supported star
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.IntrinsicApproximation
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open RitzMain.Geometry.AffineInterpolation Set Metric MeasureTheory Filter
open Public CompatibleNodal Geometry.ExceptionalClusters
open scoped Classical BigOperators NNReal ENNReal Distributions Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

open ExceptionalClusterNodal

theorem assigned_flat_supported (R : Frame Ω) (f : E d → ℝ) {K : Set (E d)}
    (hK : K ⊆ (Ω : Set (E d)))
    (hstar : ∀ i a, assigned R.mesh f (physicalVertex R.mesh i a) ≠ 0 →
      (R.mesh.T i).cell ⊆ K) :
    FlatOnBad R.mesh (assigned R.mesh f) := by
  intro b
  refine ⟨f (point R.mesh b),?_⟩
  intro i a hx
  by_cases h : physicalVertex R.mesh i a ∈ (Ω : Set (E d))
  · obtain ⟨t,he⟩ := vertex_alignment R i a h b.val hx
    rw [he]
    exact assigned_bad_vertex _ _ _ _
  · have hg : assigned R.mesh f (physicalVertex R.mesh i a) = 0 := by
      by_contra hn
      exact h (hK (hstar i a hn (physicalVertex_mem _ _ _)))
    have hb : f (point R.mesh b) = 0 := by
      by_contra hn
      have hn' : assigned R.mesh f (physicalVertex R.mesh b.val 0) ≠ 0 := by
        rw [assigned_bad_vertex R.mesh f b]
        exact hn
      exact h (hK (hstar b.val 0 hn' hx))
    exact hg.trans hb.symm

end RitzPk.Completion.IntrinsicApproximation
