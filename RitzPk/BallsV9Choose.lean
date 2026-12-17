import RitzPk.BallsV9Volume
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace RitzPk.AffineInterior.Balls
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open Set MeasureTheory Filter Metric Completion Completion.Public Completion.AvailableScales
open Completion.IntrinsicApproximation
open scoped Classical ENNReal Distributions Topology
variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)} {r ell : ℝ}

open Completion.Geometry.ExceptionalClusters CompatibleNodal
theorem choices (hd : 0 < d) (B : Sequence Ω) (fine : CatalogueFine B)
    (neighbors : LocalNeighborComparability B) (bad : VanishingBadVolume B)
    {c : E d} (hr : 0 < r) (hk : closedBall c r ⊆ (Ω : Set (E d))) :
    ∀ᶠ m in atTop, ∀ (j : ℕ) (p : ℕ → E d),
      ∃ x : E d, (∀ i < j, rad r i < dist x (p i)) ∧
        ∃ i, x ∈ ((B.realization m).mesh.T i).cell ∧
          CleanHost (B.realization m).mesh (closedBall c r) i := by
  let K := closedBall c r
  have hU : 0 < volume (closedBall c (r/2)) :=
    (isOpen_ball.measure_pos volume ⟨c, mem_ball_self (half_pos hr)⟩).trans_le
      (measure_mono ball_subset_closedBall)
  have hsmall := influence_small hd B neighbors bad K (isCompact_closedBall _ _) hk
    (ENNReal.half_pos hU.ne')
  have hdiam : ∀ᶠ j in atTop, (B.realization j).mesh.maxDiameter < r/4 :=
    fine.eventually (Iio_mem_nhds (by positivity : 0 < r/4))
  filter_upwards [hsmall,hdiam] with j hj hH
  intro u p
  let M := (B.realization j).mesh
  obtain ⟨x,hx,hx',ha⟩ := free hd hr c p u hj
  refine ⟨x,ha,?_⟩
  change dist x c ≤ r/2 at hx
  have hm : x ∈ closure (Ω : Set (E d)) :=
    subset_closure (hk (mem_closedBall.mpr (by linarith)))
  rw [M.cover] at hm
  obtain ⟨i,hi⟩ := mem_iUnion.mp hm
  have hxc (y) (hy : y ∈ (M.T i).cell) : dist y c ≤ r/2 + r/4 := by
    have hd' := (dist_le_diam_of_mem (M.T i).compactCell.isBounded hy hi).trans
      (cell_diameter_le_actual_maximum M i)
    change M.maxDiameter < r/4 at hH
    linarith [dist_triangle y x c]
  have hiK : (M.T i).cell ⊆ K := fun y hy => mem_closedBall.mpr (by linarith [hxc y hy])
  have hall (t) (ht : ((M.T i).cell ∩ (M.T t).cell).Nonempty) : M.WholeMapAffine t := by
    by_contra hb
    have hn := touches_inside (B.realization j) i t (hiK.trans hk) ht
    have htK : (M.T t).cell ⊆ K := by
      obtain ⟨y,hy,hy'⟩ := ht
      intro z hz
      apply mem_closedBall.mpr
      have hd' := (dist_le_diam_of_mem (M.T t).compactCell.isBounded hz hy').trans
        (cell_diameter_le_actual_maximum M t)
      change M.maxDiameter < r/4 at hH
      linarith [dist_triangle z y c,hxc y hy]
    exact hx' (cell_subset_influence M K ⟨t,hb⟩ htK (vertexNeighbors_symm _ hn) hi)
  exact ⟨i,hi,hiK,hall i ⟨x,hi,hi⟩,fun t _ => hall t⟩

theorem recursive_pick (Q : ℕ → E d → Prop) (step : ∀ (j : ℕ) (p : ℕ → E d),
    ∃ x, (∀ i < j, rad r i < dist x (p i)) ∧ Q j x) :
    ∃ p : ℕ → E d, ∀ j, (∀ i < j, rad r i < dist (p j) (p i)) ∧ Q j (p j) := by
  choose g hg using step
  let f : (j : ℕ) → ((i : ℕ) → i < j → E d) → E d :=
    fun j prev => g j (fun i => if hi : i < j then prev i hi else 0)
  let p := WellFounded.fix (C := fun _ => E d) Nat.lt_wfRel.wf f
  refine ⟨p,?_⟩
  intro j
  have he : p j = g j (fun i => if i < j then p i else 0) :=
    WellFounded.fix_eq Nat.lt_wfRel.wf f j
  rw [he]
  refine ⟨?_,(hg _ _).2⟩
  intro i hi
  simpa only [if_pos hi] using (hg j (fun i => if i < j then p i else 0)).1 i hi

end RitzPk.AffineInterior.Balls
end
