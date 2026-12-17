import RitzPk.Completion.Core.CompactClearance
import RitzMain.Realization.UniformHostCollarCover

/-!
# Actual boundary cells give interior balls

This is the seed-free geometric direction of G13. The physical inradius
is the existing supremum of radii of ACTUAL contained closed balls. We
use a strict half-radius, so no attainment claim for that supremum is
needed. Boundary contact includes contact at a vertex or lower face.

The separate scale lemma uses the first physical maximum below a requested
threshold and a successor ratio. A logarithmic-index window is not used
as a substitute for that physical ratio.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Filter
open scoped Topology ENNReal

variable {d : ℕ} {U Ω : TopologicalSpace.Opens (E d)}

/-- Positive actual maximum diameter prevents an empty computed domain.
This uses the actual top-cell hull and the original interior-fit field. -/
theorem domain_nonempty_of_mesh_max_pos (M : BoundaryFittedMesh U)
    (hmax : 0 < M.maxDiameter) : (U : Set (E d)).Nonempty := by
  have hvalues : M.diameterValues.Nonempty := by
    by_contra h
    have he := Set.not_nonempty_iff_eq_empty.mp h
    have hzero : M.maxDiameter = 0 := by
      simp only [BoundaryFittedMesh.maxDiameter, he, Real.sSup_empty]
    linarith
  obtain ⟨a, s, hs⟩ := hvalues
  have hint : (interior (simplicialTopCellHull M.complex s)).Nonempty := by
    change (interior (convexHull ℝ (s.val : Set (E d)))).Nonempty
    rw [← range_physicalTopCellBasis M.complex s]
    exact affineBasisHull_interior_nonempty _
  exact hint.mono (M.interior_fit s)

/-- The selected scale is comparable to the requested threshold using
the ACTUAL successor ratio. Monotonicity is not needed for this direction. -/
theorem exists_physical_scale_between
    (H : ℕ → ℝ) (hzero : Tendsto H atTop (𝓝 0))
    {R t : ℝ} (hR : 0 < R) (ht : 0 < t) (ht0 : t ≤ H 0)
    (hratio : ∀ m, H m ≤ R*H (m+1)) :
    ∃ m : ℕ, t/R ≤ H m ∧ H m < t := by
  have hex : ∃ m : ℕ, H m < t := (hzero.eventually (Iio_mem_nhds ht)).exists
  let n := Nat.find hex
  have hn : H n < t := Nat.find_spec hex
  have hn0 : n ≠ 0 := by
    intro h
    rw [h] at hn
    exact (not_lt_of_ge ht0) hn
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  have hprev : t ≤ H m := by
    apply le_of_not_gt
    exact Nat.find_min hex (by change m < n; omega)
  refine ⟨n, ?_, hn⟩
  apply (div_le_iff₀ hR).mpr
  have h := hprev.trans (hratio m)
  simpa only [hm, Nat.succ_eq_add_one, mul_comm] using h

/-- At every target boundary point, a boundary-coarse, shape-bounded
physical mesh contains an actual ball with radius proportional to its
maximum. The ball lies in the ambient domain and stays within one cell
diameter plus the stated Hausdorff boundary error. -/
theorem boundary_coarse_mesh_ball (hd : 0 < d)
    (M : BoundaryFittedMesh U) (hcompact : IsCompact (closure (U : Set (E d))))
    (hinside : closure (U : Set (E d)) ⊆ (Ω : Set (E d)))
    (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    {κ a b : ℝ} (hκ : 0 < κ) (ha : 0 < a)
    (hshape : M.ShapeBound κ) (hmax : 0 < M.maxDiameter)
    (hcoarse : ∀ s : simplicialTopCells M.complex,
      (simplicialTopCellHull M.complex s ∩ frontier (U : Set (E d))).Nonempty →
        a*M.maxDiameter ≤ diam (simplicialTopCellHull M.complex s))
    (herror : hausdorffDist (frontier (U : Set (E d)))
      (frontier (Ω : Set (E d))) ≤ b*M.maxDiameter)
    {y : E d} (hy : y ∈ frontier (Ω : Set (E d))) :
    ∃ z : E d, ball z (a*M.maxDiameter/(2*κ)) ⊆
      (Ω : Set (E d)) ∩ closedBall y ((b+1)*M.maxDiameter) := by
  letI : NeZero d := ⟨by omega⟩
  have hUne := domain_nonempty_of_mesh_max_pos M hmax
  have hUb : Bornology.IsBounded (U : Set (E d)) :=
    hcompact.isBounded.subset subset_closure
  have hUf := bounded_open_frontier_nonempty hd U hUb hUne
  have hUfc : IsCompact (frontier (U : Set (E d))) :=
    hcompact.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hfin : hausdorffEDist (frontier (Ω : Set (E d)))
      (frontier (U : Set (E d))) ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded ⟨y, hy⟩ hUf
      (hΩ.closure.subset frontier_subset_closure) hUfc.isBounded
  obtain ⟨p, hp, hdist⟩ := hUfc.exists_infDist_eq_dist hUf y
  have hpnear : dist y p ≤ b*M.maxDiameter := by
    rw [← hdist]
    apply (infDist_le_hausdorffDist_of_mem hy hfin).trans
    simpa only [hausdorffDist_comm] using herror
  obtain ⟨s, hps⟩ := M.exists_top_cell_of_closure (frontier_subset_closure hp)
  let S := simplicialTopCellHull M.complex s
  have hSbounded : Bornology.IsBounded S := simplicialTopCellHull_isBounded M.complex s
  have hSne : S.Nonempty := ⟨p, hps⟩
  have hSin : S ⊆ (Ω : Set (E d)) := by
    intro x hx
    apply hinside
    rw [← M.carrier_eq]
    exact M.complex.convexHull_subset_space s.property.1 hx
  have hdiam : diam S ≤ M.maxDiameter :=
    le_csSup M.diameterValues_finite.bddAbove ⟨s, rfl⟩
  have hlow : a*M.maxDiameter ≤ diam S := hcoarse s ⟨p, hps, hp⟩
  have hrho : 0 < physicalInradius S := (hshape s).1
  have hshape' : diam S ≤ κ*physicalInradius S :=
    (div_le_iff₀ hrho).mp (hshape s).2
  have hrad : a*M.maxDiameter/(2*κ) < physicalInradius S := by
    apply (div_lt_iff₀ (by positivity : 0 < 2*κ)).mpr
    nlinarith [mul_pos hκ hrho]
  obtain ⟨r, ⟨hr, z, hz⟩, hsmall⟩ :=
    (lt_csSup_iff (inscribedRadii_bddAbove hSbounded)
      (inscribedRadii_nonempty hSne)).mp hrad
  have hball : ball z (a*M.maxDiameter/(2*κ)) ⊆ S :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall hsmall.le)).trans hz
  refine ⟨z, ?_⟩
  intro x hx
  have hxS := hball hx
  refine ⟨hSin hxS, ?_⟩
  change dist x y ≤ (b+1)*M.maxDiameter
  have hxp : dist x p ≤ M.maxDiameter :=
    (dist_le_diam_of_mem hSbounded hxS hps).trans hdiam
  have hpy : dist p y ≤ b*M.maxDiameter := by
    simpa only [dist_comm] using hpnear
  have htriangle := dist_triangle x p y
  nlinarith

end RitzPk.Completion.Geometry
