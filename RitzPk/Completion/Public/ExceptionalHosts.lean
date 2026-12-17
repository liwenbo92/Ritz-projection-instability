import RitzPk.Completion.Public.SuppliedApproximationData
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Actual affine hosts from a locally vanishing exceptional region

The host is an entire cell of the prescribed mesh, inside one fixed
compact subset of the actual open domain.  The proof uses actual maximum
diameters and cell coverage.  It does not need normalized exceptional
maps, degree information, nesting, or an approximation theorem, and it
does not promise a coarse-host lower bound or useful logarithmic windows.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev Set Filter MeasureTheory Metric
open scoped Topology ENNReal BigOperators

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

theorem cell_diameter_le_actual_maximum {D : TopologicalSpace.Opens (E d)}
    (M : MappedMesh D) (i : Fin M.n) : Metric.diam (M.T i).cell ≤ M.maxDiameter :=
  le_csSup M.diameterValues_finite.bddAbove (Set.mem_range_self i)

/-- The `1` in the weighted cost controls ordinary exceptional volume.
This comparison stays in ENNReal; a nonintegrable real integral is never
used as a zero distortion cost. -/
theorem badVolume_le_weightedBadVolume (B : MappedCatalogue Ω)
    (j : ℕ) (K : Set (E d)) :
    volume (K ∩ exceptionalRegion (B.realization j).mesh) ≤ weightedBadVolume B j K := by
  classical
  let M := (B.realization j).mesh
  have hset : K ∩ exceptionalRegion M =
      ⋃ i ∈ exceptionalCells M, K ∩ (M.T i).cell := by
    ext x
    simp only [exceptionalRegion, mem_inter_iff, mem_iUnion]
    aesop
  rw [hset]
  apply (measure_biUnion_finset_le (exceptionalCells M)
    (fun i => K ∩ (M.T i).cell)).trans
  apply Finset.sum_le_sum
  intro i hi
  change volume (K ∩ (M.T i).cell) ≤
    ∫⁻ x in K ∩ (M.T i).cell,
      ENNReal.ofReal (1+(Metric.diam (M.T i).cell)^2*‖fderiv ℝ (M.T i).inverse x‖^2)
  rw [← setLIntegral_one (K ∩ (M.T i).cell)]
  apply lintegral_mono
  intro x
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))

theorem VanishingWeightedBadVolume.vanishingBadVolume (B : MappedCatalogue Ω)
    (h : VanishingWeightedBadVolume B) : VanishingBadVolume B := by
  intro K hK hinside
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h K hK hinside)
    (fun _ => bot_le)
    (fun j => badVolume_le_weightedBadVolume B j K)

/-- A fixed positive-volume interior ball cannot eventually be covered
by the exceptional region.  Select a point outside that region and an
actual closed cell through it; fineness localizes the entire cell. -/
theorem eventualAffineHosts_of_badVolume (B : MappedCatalogue Ω)
    (hne : (Ω : Set (E d)).Nonempty) (fine : CatalogueFine B)
    (bad : VanishingBadVolume B) : Nonempty (EventualAffineHosts B) := by
  classical
  obtain ⟨c, hc⟩ := hne
  obtain ⟨R, hR, hclosed⟩ := nhds_basis_closedBall.mem_iff.mp (Ω.isOpen.mem_nhds hc)
  let K : Set (E d) := closedBall c R
  let U : Set (E d) := ball c (R/2)
  have hK : IsCompact K := isCompact_closedBall c R
  have hUK : U ⊆ K := by
    intro x hx
    change dist x c ≤ R
    have hx' : dist x c < R/2 := hx
    linarith
  have hUpos : 0 < volume U :=
    isOpen_ball.measure_pos volume ⟨c, mem_ball_self (half_pos hR)⟩
  have hsmall : ∀ᶠ j in atTop,
      volume (K ∩ exceptionalRegion (B.realization j).mesh) < volume U :=
    (bad K hK hclosed).eventually (Iio_mem_nhds hUpos)
  have hdiam : ∀ᶠ j in atTop, (B.realization j).mesh.maxDiameter < R/2 :=
    fine.eventually (Iio_mem_nhds (half_pos hR))
  have hhost : ∀ᶠ j in atTop, ∃ i : Fin (B.realization j).mesh.n,
      (B.realization j).mesh.WholeMapAffine i ∧
        ((B.realization j).mesh.T i).cell ⊆ K := by
    filter_upwards [hsmall, hdiam] with j hj hH
    let M := (B.realization j).mesh
    have hnot : ¬ U ⊆ exceptionalRegion M := by
      intro hcover
      have hmeasure : volume U ≤ volume (K ∩ exceptionalRegion M) :=
        measure_mono (fun x hx => ⟨hUK hx, hcover hx⟩)
      exact (not_lt_of_ge hmeasure) hj
    obtain ⟨x, hx, hxgood⟩ := Set.not_subset.mp hnot
    have hxclosure : x ∈ closure (Ω : Set (E d)) := subset_closure (hclosed (hUK hx))
    rw [M.cover] at hxclosure
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hxclosure
    have haffine : M.WholeMapAffine i := by
      by_contra hbad
      apply hxgood
      apply mem_iUnion₂.mpr
      refine ⟨i, ?_, hxi⟩
      simp only [exceptionalCells, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hbad
    refine ⟨i, haffine, ?_⟩
    intro y hy
    have hyx := dist_le_diam_of_mem (M.T i).compactCell.isBounded hy hxi
    have hcell := cell_diameter_le_actual_maximum M i
    have hxc : dist x c < R/2 := hx
    change dist y c ≤ R
    have htriangle := dist_triangle y x c
    linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp hhost
  exact ⟨{
    core := K, compact := hK, inside := hclosed, start := N
    host := fun j hj => Classical.choose (hN j hj)
    affine := fun j hj => (Classical.choose_spec (hN j hj)).1
    localized := fun j hj => (Classical.choose_spec (hN j hj)).2 }⟩

theorem eventualAffineHosts_of_weightedBadVolume (B : MappedCatalogue Ω)
    (hne : (Ω : Set (E d)).Nonempty) (fine : CatalogueFine B)
    (bad : VanishingWeightedBadVolume B) : Nonempty (EventualAffineHosts B) :=
  eventualAffineHosts_of_badVolume B hne fine (bad.vanishingBadVolume B)

end RitzPk.Completion.Public
