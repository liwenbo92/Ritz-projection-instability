import RitzPk.Completion.Public.PolynomialProjectedImage

/-!
# A common fixed reconstruction from the original presentation

Use one ordinary fine dyadic subdivision. It is a preparation, separate
from the two indices of the later graded mesh history. Its choice
precedes the selected seams, the solution degree and all grading data.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open RitzPk.Completion.Geometry PersistentFixed Set Metric MeasureTheory Filter
open PolynomialHistory
open scoped Classical NNReal Topology

variable {d q : ℕ} {Ω : TopologicalSpace.Opens (E d)}

namespace PolynomialHistory.FaceJet

def preparation (R : FixedRealization Ω) (m : ℕ) : RawSubdivision R where
  mesh := (FixedGrid.rawDyadic R m).mesh
  parent := FixedGrid.rawParent R (2^m) (pow_pos (by decide : (0:ℕ) < 2) m)
  referenceInto := FixedGrid.raw_referenceInto R (2^m) (pow_pos (by decide : (0:ℕ) < 2) m)
  forward_eq := FixedGrid.raw_forward R (2^m) (pow_pos (by decide : (0:ℕ) < 2) m)
  inverse_eq := FixedGrid.raw_inverse R (2^m) (pow_pos (by decide : (0:ℕ) < 2) m)
  faceToFace := (FixedGrid.rawDyadic R m).faceToFace
  compatible := (FixedGrid.rawDyadic R m).compatible
  boundaryFitted := (FixedGrid.rawDyadic R m).boundaryFitted

theorem interior_host (M : MappedMesh Ω) {x : E d} {r : ℝ}
    (hx : x ∈ (Ω : Set (E d))) (hr : ball x r ⊆ (Ω : Set (E d))) (hm : M.maxDiameter < r) :
    ∃ i, Disjoint (M.T i).cell (frontier (Ω : Set (E d))) := by
  have hx' : x ∈ closure (Ω : Set (E d)) := subset_closure hx
  rw [M.cover] at hx'
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx'
  refine ⟨i,Set.disjoint_left.mpr ?_⟩
  intro y hy hfront
  have hd := (dist_le_diam_of_mem (M.T i).compactCell.isBounded hy hi).trans
    (CompatibleNodal.cell_diameter_le_maximum M i)
  rw [frontier,Ω.isOpen.interior_eq] at hfront
  exact hfront.2 (hr (mem_ball.mpr (hd.trans_lt hm)))

end PolynomialHistory.FaceJet

set_option maxHeartbeats 2400000 in
theorem projected_reconstruction (hd : 2 ≤ d) (hq : 1 ≤ q) (P : BoundaryPresentation Ω q)
    (hne : (Ω : Set (E d)).Nonempty) :
    ∃ T : ReconstructedBoundaryReference P,
      (∀ i, Nonempty (RegularCellExtension (T.realization.mesh.T i) q)) ∧
      Nonempty (JetTransfer P T.realization) := by
  let R := P.realization.toRegularRealization.toFixedRealization
  have hd' : 0 < d := by omega
  obtain ⟨_,κ,_,hk,hshape⟩ := FixedGrid.raw_reference_bounds hd' R
  obtain ⟨h,hchange,hpos⟩ := ((FaceJet.projected_change P hk).and
    (self_mem_nhdsWithin : ∀ᶠ h : ℝ in 𝓝[>] 0, h ∈ Ioi 0)).exists
  obtain ⟨x,hx⟩ := hne
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (Ω.isOpen.mem_nhds hx)
  obtain ⟨m,hm⟩ := ((FixedGrid.rawDyadic_maxDiameter_tendsto hd' R).eventually
    (gt_mem_nhds (lt_min (show 0 < h from hpos) hr))).exists
  let S := FaceJet.preparation R m
  have hsize : S.mesh.maxDiameter < min h r := hm
  have hsh : NodalImage.RefShape S.mesh κ :=
    fun i => (hshape (2^m) (pow_pos (by decide : (0:ℕ) < 2) m) i).2
  obtain ⟨Z,g,hg,he,hi⟩ := hchange S hsh (hsize.le.trans (min_le_left _ _))
  obtain ⟨j,hj⟩ := FaceJet.interior_host S.mesh hx hball (hsize.trans_le (min_le_right _ _))
  let X : ProjectedImage P S.realization := {
    home := Z.home hd
    lip := Z.lipschitz hd
    invLip := Z.inverse_lipschitz hd
    onto := Z.image hd
    fixed := by
      intro y hy
      rw [frontier,Ω.isOpen.interior_eq] at hy
      exact Z.fixed hd hy.2
    g := g
    jets := hg
    chart := by
      intro i y hy
      exact (he i y hy).trans (Z.home_apply hd _).symm }
  obtain ⟨Y⟩ := volume_trace_refinement P S
  exact X.reconstruction hq Y ⟨j,Prism.referenceSecant S.mesh j,hi j hj⟩

theorem projected_top_volume (hd : 2 ≤ d) (hq : 1 ≤ q) (P : BoundaryPresentation Ω q)
    (hp : P.Holder 1) (hne : (Ω : Set (E d)).Nonempty) :
    ∃ T : ReconstructedBoundaryReference P, TopVolume T.realization q := by
  obtain ⟨T,reg,⟨tr⟩⟩ := projected_reconstruction hd hq P hne
  exact ⟨T,reg,tr.holder zero_lt_one le_rfl hp⟩

/-- Direct P03 entry independent of the two-clock existence problem. -/
theorem P03_projected_single_clock (hd : 2 ≤ d) (q : ℕ) (hq : 1 ≤ q)
    (P : BoundaryPresentation Ω q) (hP : P.Holder 1)
    (joins : P.MixedJoins q) (hne : (Ω : Set (E d)).Nonempty) :
    ∃ R : ReconstructedBoundaryReference P,
    ∃ B : TopologicalSpace.Opens (E d), Ω ≤ B ∧ Bornology.IsBounded (B : Set (E d)) ∧
      ∀ k : ℕ, 1 ≤ k → ∀ ell : ℝ, 0 < ell →
        PolynomialSingleClockStrong R.realization R.core joins.selected B q k hd ell := by
  obtain ⟨T,ht⟩ := projected_top_volume hd hq P hP hne
  exact ⟨T,P03_from_volume hd hq hP joins T ht⟩

end RitzPk.Completion.Public
