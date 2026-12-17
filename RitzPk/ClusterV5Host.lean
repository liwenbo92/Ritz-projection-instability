import RitzPk.ClusterV5Star
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace RitzPk.Completion.IntrinsicApproximation
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open RitzMain.Geometry.AffineInterpolation Set Metric MeasureTheory Filter
open Public CompatibleNodal Geometry.ExceptionalClusters
open scoped Classical BigOperators NNReal ENNReal Distributions Topology
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

def CleanHost (M : MappedMesh Ω) (K : Set (E d)) (i : Fin M.n) : Prop :=
  (M.T i).cell ⊆ K ∧ M.WholeMapAffine i ∧
    ∀ t, t ≠ i → ((M.T i).cell ∩ (M.T t).cell).Nonempty → M.WholeMapAffine t

theorem clean_hosts (hd : 0 < d) (B : Sequence Ω) (fine : CatalogueFine B)
    (neighbors : LocalNeighborComparability B) (bad : VanishingBadVolume B)
    {c : E d} {r : ℝ} (hr : 0 < r) (hk : closedBall c r ⊆ (Ω : Set (E d))) :
    ∀ᶠ j in atTop, ∃ i, CleanHost (B.realization j).mesh (closedBall c r) i := by
  let K := closedBall c r
  let U := ball c (r/2)
  have hU : 0 < volume U :=
    isOpen_ball.measure_pos volume ⟨c, mem_ball_self (half_pos hr)⟩
  have hsmall := influence_small hd B neighbors bad K (isCompact_closedBall _ _) hk hU
  have hdiam : ∀ᶠ j in atTop, (B.realization j).mesh.maxDiameter < r/4 :=
    fine.eventually (Iio_mem_nhds (by positivity : 0 < r/4))
  filter_upwards [hsmall,hdiam] with j hj hH
  let M := (B.realization j).mesh
  obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp (show ¬ U ⊆ influenceRegion M K
    from fun h => hj.not_ge (measure_mono h))
  change dist x c < r/2 at hx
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
  exact ⟨i,hiK,hall i ⟨x,hi,hi⟩,fun t _ => hall t⟩

end RitzPk.Completion.IntrinsicApproximation
