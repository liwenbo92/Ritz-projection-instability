import RitzPk.Completion.Geometry.FixedChartTopology
import RitzPk.Completion.Geometry.HostChartTransport
import Mathlib.Topology.Connected.Basic

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.FixedChart
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric
open scoped BigOperators Topology

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}

theorem cell_diameter_pos (hd : 0 < d) (M : MappedMesh D) (i : Fin M.n) :
    0 < diam (M.T i).cell := by
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  letI : Nontrivial (E d) := inferInstance
  obtain ⟨x, hx⟩ := M.interiorsNonempty i
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (mem_interior_iff_mem_nhds.mp hx)
  have hb := Metric.diam_mono hball (M.T i).compactCell.isBounded
  rw [Metric.diam_closedBall_eq x hr.le] at hb
  linarith

theorem diameters_pos (hd : 0 < d) (M : MappedMesh D) :
    0 < M.minDiameter ∧ 0 < M.maxDiameter := by
  obtain ⟨r, hr⟩ := M.diameterValues_finite.isCompact.exists_isLeast M.diameterValues_nonempty
  have hmin : 0 < M.minDiameter := by
    obtain ⟨i, hi⟩ := hr.1
    change 0 < sInf M.diameterValues
    rw [hr.csInf_eq, ← hi]
    exact cell_diameter_pos hd M i
  exact ⟨hmin, hmin.trans_le M.minDiameter_le_maxDiameter⟩

theorem cell_diameter_bounds (M : MappedMesh D) (i : Fin M.n) :
    M.minDiameter ≤ diam (M.T i).cell ∧ diam (M.T i).cell ≤ M.maxDiameter :=
  ⟨csInf_le M.diameterValues_finite.bddBelow (mem_range_self i),
    le_csSup M.diameterValues_finite.bddAbove (mem_range_self i)⟩

/-- One explicit constant, computed from the original finite cells.
It is independent of any future resolution, grading or source depth. -/
def normalizationConstant (R : FixedRealization D) : ℝ :=
  1 + ∑ i : Fin R.mesh.n,
    max (R.chartBound i * diam (R.mesh.T i).cell)
      (R.chartBound i / diam (R.mesh.T i).cell)

theorem normalizationConstant_pos (R : FixedRealization D) :
    0 < normalizationConstant R := by
  have hsum : 0 ≤ ∑ i : Fin R.mesh.n,
      max (R.chartBound i * diam (R.mesh.T i).cell)
        (R.chartBound i / diam (R.mesh.T i).cell) := by
    apply Finset.sum_nonneg
    intro i hi
    exact (mul_nonneg (R.chartBiLipschitz i).1.le diam_nonneg).trans (le_max_left _ _)
  unfold normalizationConstant
  linarith

theorem normalizationConstant_bounds (R : FixedRealization D) (i : Fin R.mesh.n) :
    R.chartBound i * diam (R.mesh.T i).cell ≤ normalizationConstant R ∧
      R.chartBound i / diam (R.mesh.T i).cell ≤ normalizationConstant R := by
  have hsum := Finset.single_le_sum (f := fun j => max (R.chartBound j * diam (R.mesh.T j).cell) (R.chartBound j / diam (R.mesh.T j).cell))
    (fun j (_hj : j ∈ (Finset.univ : Finset (Fin R.mesh.n))) =>
      (mul_nonneg (R.chartBiLipschitz j).1.le diam_nonneg).trans (le_max_left _ _))
    (Finset.mem_univ i)
  have hmax : max (R.chartBound i * diam (R.mesh.T i).cell)
      (R.chartBound i / diam (R.mesh.T i).cell) ≤ normalizationConstant R := by
    unfold normalizationConstant
    linarith
  exact ⟨(le_max_left _ _).trans hmax, (le_max_right _ _).trans hmax⟩

/-- Finite individual chart bounds produce the required normalization
of this fixed realization, with no new regularity premise. -/
theorem metricBounds (hd : 0 < d) (R : FixedRealization D) :
    R.mesh.MetricBounds (normalizationConstant R) := by
  refine ⟨normalizationConstant_pos R, ?_⟩
  intro i x hx y hy
  have hL := R.chartBiLipschitz i
  have hD := cell_diameter_pos hd R.mesh i
  have hN := normalizationConstant_pos R
  have hb := normalizationConstant_bounds R i
  have hlow : diam (R.mesh.T i).cell / normalizationConstant R ≤
      1 / R.chartBound i := by
    apply (div_le_div_iff₀ hN hL.1).mpr
    simpa only [one_mul, mul_comm] using hb.1
  have hupp : R.chartBound i ≤ normalizationConstant R * diam (R.mesh.T i).cell :=
    (div_le_iff₀ hD).mp hb.2
  constructor
  · exact (mul_le_mul_of_nonneg_right hlow dist_nonneg).trans
      (by simpa only [one_div, inv_mul_eq_div] using (hL.2 x hx y hy).1)
  · exact (hL.2 x hx y hy).2.trans
      (mul_le_mul_of_nonneg_right hupp dist_nonneg)

/-- Actual subcell diameters are compared before taking any finite
minimum or maximum.  The original map is used on every point. -/
theorem image_diameter_bounds (T : MappedCell d) {L : ℝ}
    (hL : ClosedCellBiLipschitz T L) {S : Set (E d)}
    (hS : S ⊆ T.refCell) (hc : IsCompact S) :
    diam S / L ≤ diam (T.forward '' S) ∧
      diam (T.forward '' S) ≤ L * diam S := by
  have hImage : IsCompact (T.forward '' S) := hc.image_of_continuousOn (T.forwardCont.mono hS)
  have hupper : diam (T.forward '' S) ≤ L * diam S := by
    apply Metric.diam_le_of_forall_dist_le (mul_nonneg hL.1.le diam_nonneg)
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (hL.2 x (hS hx) y (hS hy)).2.trans
      (mul_le_mul_of_nonneg_left (dist_le_diam_of_mem hc.isBounded hx hy) hL.1.le)
  have hback : diam S ≤ L * diam (T.forward '' S) := by
    apply Metric.diam_le_of_forall_dist_le (mul_nonneg hL.1.le diam_nonneg)
    intro x hx y hy
    have hdist := (hL.2 x (hS hx) y (hS hy)).1
    have hImageDist := dist_le_diam_of_mem hImage.isBounded
      (mem_image_of_mem T.forward hx) (mem_image_of_mem T.forward hy)
    have h := (div_le_iff₀ hL.1).mp (hdist.trans hImageDist)
    simpa only [mul_comm] using h
  exact ⟨(div_le_iff₀ hL.1).mpr (by simpa only [mul_comm] using hback), hupper⟩

/-- A second finite constant controls the two-sided unnormalized chart
bounds uniformly.  Unlike MetricBounds it does not divide by cell size. -/
def commonChartBound (R : FixedRealization D) : ℝ := 1 + ∑ i, R.chartBound i

theorem commonChartBound_pos (R : FixedRealization D) : 0 < commonChartBound R := by
  have hsum : 0 ≤ ∑ i, R.chartBound i := Finset.sum_nonneg
    (fun i _ => (R.chartBiLipschitz i).1.le)
  unfold commonChartBound
  linarith

theorem chartBound_le_common (R : FixedRealization D) (i : Fin R.mesh.n) :
    R.chartBound i ≤ commonChartBound R := by
  have h := Finset.single_le_sum (fun j _ => (R.chartBiLipschitz j).1.le)
    (Finset.mem_univ i)
  unfold commonChartBound
  linarith

theorem common_biLipschitz (R : FixedRealization D) (i : Fin R.mesh.n) :
    ClosedCellBiLipschitz (R.mesh.T i) (commonChartBound R) := by
  refine ⟨commonChartBound_pos R, ?_⟩
  intro x hx y hy
  have h := (R.chartBiLipschitz i).2 x hx y hy
  refine ⟨?_, h.2.trans (mul_le_mul_of_nonneg_right (chartBound_le_common R i) dist_nonneg)⟩
  exact (div_le_div_of_nonneg_left dist_nonneg (R.chartBiLipschitz i).1
    (chartBound_le_common R i)).trans h.1

/-- An actual reference inscribed ball gives an actual physical ball.
The finite-mesh open-chart theorem supplies openness.  Connectedness of
the physical ball prevents escape through a frontier whose distance is
bounded below by the original co-Lipschitz inequality. -/
theorem image_closedBall_subset (R : FixedRealization D) (i : Fin R.mesh.n)
    {S : Set (E d)} (hS : S ⊆ (R.mesh.T i).refCell) (hc : IsCompact S)
    {c : E d} {r : ℝ} (hr : 0 < r) (hball : closedBall c r ⊆ S) :
    closedBall ((R.mesh.T i).forward c) (r / (2 * R.chartBound i)) ⊆
      (R.mesh.T i).forward '' S := by
  let T := R.mesh.T i
  let P := T.forward '' S
  have hL := R.chartBiLipschitz i
  have hcS : c ∈ S := hball (mem_closedBall_self hr.le)
  have hcInt : c ∈ interior S :=
    interior_maximal (ball_subset_closedBall.trans hball) isOpen_ball (mem_ball_self hr)
  have hcenter : T.forward c ∈ interior P :=
    image_interior_subset R.mesh R.faceToFace R.boundaryFitted i hS
      (mem_image_of_mem T.forward hcInt)
  have hPc : IsCompact P := hc.image_of_continuousOn (T.forwardCont.mono hS)
  have hfront : ∀ y ∈ frontier P, r / R.chartBound i ≤ dist y (T.forward c) := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ :=
      image_frontier_subset R.mesh R.faceToFace R.boundaryFitted i hS hc hy
    have hxS : x ∈ S := by
      have h := frontier_subset_closure hx
      rwa [hc.isClosed.closure_eq] at h
    have hxr : r ≤ dist x c := by
      apply le_of_not_gt
      intro hlt
      have hxInt : x ∈ interior S :=
        interior_maximal (ball_subset_closedBall.trans hball) isOpen_ball hlt
      exact hx.2 hxInt
    calc
      r / R.chartBound i ≤ dist x c / R.chartBound i :=
        div_le_div_of_nonneg_right hxr hL.1.le
      _ ≤ dist (T.forward x) (T.forward c) := (hL.2 x (hS hxS) c (hS hcS)).1
      _ = dist y (T.forward c) := by rw [hxy]
  have hcover : ball (T.forward c) (r / R.chartBound i) ⊆ interior P ∪ Pᶜ := by
    intro y hy
    by_cases hyP : y ∈ P
    · left
      by_contra hyInt
      have hyFront : y ∈ frontier P := by
        rw [frontier, hPc.isClosed.closure_eq]
        exact ⟨hyP, hyInt⟩
      exact (not_lt_of_ge (hfront y hyFront)) hy
    · exact Or.inr hyP
  have hmiss : Disjoint (interior P) Pᶜ :=
    Set.disjoint_left.mpr (fun _ hy hyc => hyc (interior_subset hy))
  have hsmall : ball (T.forward c) (r / R.chartBound i) ⊆ interior P :=
    IsPreconnected.subset_left_of_subset_union isOpen_interior hPc.isClosed.isOpen_compl
      hmiss hcover ⟨T.forward c, mem_ball_self (div_pos hr hL.1), hcenter⟩
      (convex_ball _ _).isPreconnected
  have hhalf : r / (2 * R.chartBound i) < r / R.chartBound i := by
    have hpos := div_pos hr hL.1
    have he : r / (2 * R.chartBound i) = (r / R.chartBound i) / 2 := by
      field_simp [hL.1.ne']
      try ring
    rw [he]
    linarith
  intro y hy
  exact interior_subset (hsmall (hy.trans_lt hhalf))

/-- The physical inradius is the genuine contained-ball supremum.
It is compared by transporting every actual reference inscribed ball. -/
theorem image_inradius_lower (hd : 0 < d) (R : FixedRealization D) (i : Fin R.mesh.n)
    {S : Set (E d)} (hS : S ⊆ (R.mesh.T i).refCell) (hc : IsCompact S)
    (hne : S.Nonempty) :
    physicalInradius S / (2 * R.chartBound i) ≤
      physicalInradius ((R.mesh.T i).forward '' S) := by
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  letI : Nontrivial (E d) := inferInstance
  have hL := (R.chartBiLipschitz i).1
  have hImage := hc.image_of_continuousOn ((R.mesh.T i).forwardCont.mono hS)
  have hImageRadius := physicalInradius_nonneg (hne.image _) hImage.isBounded
  apply (div_le_iff₀ (by positivity : 0 < 2 * R.chartBound i)).mpr
  change sSup (inscribedRadii S) ≤ _
  apply csSup_le (inscribedRadii_nonempty hne)
  intro r hr
  obtain ⟨hr0, c, hball⟩ := hr
  by_cases hrpos : 0 < r
  · have hb := image_closedBall_subset R i hS hc hrpos hball
    have hin := le_physicalInradius_of_closedBall hImage.isBounded
      (div_nonneg hr0 (by positivity : 0 ≤ 2 * R.chartBound i)) hb
    exact (div_le_iff₀ (by positivity : 0 < 2 * R.chartBound i)).mp hin
  · have hrzero : r = 0 := le_antisymm (le_of_not_gt hrpos) hr0
    rw [hrzero]
    positivity

/-- Uniform reference shape survives the original bi-Lipschitz chart
with an explicit fixed loss.  This statement includes positivity of the
actual physical inradius, rather than assigning a nominal radius. -/
theorem image_shape_bound (hd : 0 < d) (R : FixedRealization D) (i : Fin R.mesh.n)
    {S : Set (E d)} (hS : S ⊆ (R.mesh.T i).refCell) (hc : IsCompact S)
    (hne : S.Nonempty) {κ : ℝ} (hIr : 0 < physicalInradius S)
    (hshape : diam S / physicalInradius S ≤ κ) :
    0 < physicalInradius ((R.mesh.T i).forward '' S) ∧
      diam ((R.mesh.T i).forward '' S) /
        physicalInradius ((R.mesh.T i).forward '' S) ≤ 2 * (R.chartBound i)^2 * κ := by
  have hL := (R.chartBiLipschitz i).1
  have hin := image_inradius_lower hd R i hS hc hne
  have hsmall : 0 < physicalInradius S / (2 * R.chartBound i) :=
    div_pos hIr (by positivity)
  have himg : 0 < physicalInradius ((R.mesh.T i).forward '' S) := hsmall.trans_le hin
  refine ⟨himg, ?_⟩
  calc
    _ ≤ (R.chartBound i * diam S) /
        physicalInradius ((R.mesh.T i).forward '' S) :=
      div_le_div_of_nonneg_right (image_diameter_bounds _ (R.chartBiLipschitz i) hS hc).2
        himg.le
    _ ≤ (R.chartBound i * diam S) / (physicalInradius S / (2 * R.chartBound i)) :=
      div_le_div_of_nonneg_left (mul_nonneg hL.le diam_nonneg) hsmall hin
    _ = (2 * (R.chartBound i)^2) * (diam S / physicalInradius S) := by
      field_simp [hL.ne', hIr.ne']
      try ring
    _ ≤ (2 * (R.chartBound i)^2) * κ :=
      mul_le_mul_of_nonneg_left hshape (by positivity)

end RitzPk.Completion.Geometry.FixedChart
