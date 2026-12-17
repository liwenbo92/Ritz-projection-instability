import RitzPk.IntrinsicData
import RitzPk.Completion.Geometry.IntrinsicPushforward

/-!
# Physical interior points pull back to reference interior points
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.IntrinsicApproximation
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open RitzMain.Geometry.AffineInterpolation Set Metric MeasureTheory Filter
open Public CompatibleNodal Geometry.ExceptionalClusters
open scoped Classical BigOperators NNReal ENNReal Distributions Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

open Geometry.Intrinsic

/-- Restrict the inverse to a closed physical ball and apply the same
weak change-of-variables openness theorem as for a forward map. -/
theorem inverse_interior (hd : 2 ≤ d) (T : MappedCell d) {L : ℝ}
    (hL : ClosedCellBiLipschitz T L) : MapsTo T.inverse (interior T.cell) (interior T.refCell) := by
  intro x hx
  obtain ⟨r,hr,hB⟩ := nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨f,A,hf,hA,_⟩ := forward_extension T hL
  let U := closedBall x r
  have he {y} (hy : y ∈ U) : f (T.inverse y) = y :=
    (hf (T.mapsInverse (hB hy))).trans (T.rightInverse (hB hy))
  let S : MappedCell d := {
    cell := T.inverse '' U
    compactCell := (isCompact_closedBall x r).image_of_continuousOn (T.inverseCont.mono hB)
    refCell := U
    boundedRef := isBounded_closedBall
    forward := T.inverse
    inverse := f
    mapsForward := mapsTo_image _ _
    mapsInverse := by
      rintro _ ⟨y,hy,rfl⟩
      rw [he hy]
      exact hy
    leftInverse := fun _ hy => he hy
    rightInverse := by
      rintro _ ⟨y,hy,rfl⟩
      rw [he hy]
    forwardCont := T.inverseCont.mono hB
    inverseCont := hA.continuous.continuousOn
    inverseMeasurable := hA.continuous.measurable }
  have hS : ClosedCellBiLipschitz S L := by
    refine ⟨hL.1,?_⟩
    intro y hy z hz
    have h := hL.2 _ (T.mapsInverse (hB hy)) _ (T.mapsInverse (hB hz))
    rw [T.rightInverse (hB hy),T.rightInverse (hB hz)] at h
    refine ⟨(div_le_iff₀ hL.1).mpr (h.2.trans_eq (mul_comm _ _)),?_⟩
    exact ((div_le_iff₀ hL.1).mp h.1).trans_eq (mul_comm _ _)
  have hi : x ∈ interior S.refCell :=
    mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds x hr)
  have hm := maps_reference_interior hd S hS (convex_closedBall _ _) hi
  have hsub : S.cell ⊆ T.refCell := by
    rintro _ ⟨y,hy,rfl⟩
    exact T.mapsInverse (hB hy)
  exact interior_mono hsub hm

theorem another_cell (M : MappedMesh Ω) (i : Fin M.n) {x : E d}
    (hx : x ∈ (Ω : Set (E d))) (hi : x ∉ interior (M.T i).cell) :
    ∃ j, i ≠ j ∧ x ∈ (M.T j).cell := by
  by_contra! hn
  have ht : ∀ᶠ y in 𝓝 x, ∀ j, i ≠ j → y ∉ (M.T j).cell := by
    apply Filter.eventually_all.mpr
    intro j
    by_cases h : i = j
    · exact Eventually.of_forall (fun _ h' => (h' h).elim)
    · filter_upwards [(M.T j).compactCell.isClosed.isOpen_compl.mem_nhds
        (show x ∈ (M.T j).cellᶜ from hn j h)] with _ hy
      exact fun _ => hy
  apply hi
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [ht,Ω.isOpen.mem_nhds hx] with y hy hΩ
  have hcov := subset_closure hΩ
  rw [M.cover] at hcov
  obtain ⟨j,hj⟩ := mem_iUnion.mp hcov
  by_cases h : i = j
  · exact h.symm ▸ hj
  · exact (hy j h hj).elim

end RitzPk.Completion.IntrinsicApproximation
