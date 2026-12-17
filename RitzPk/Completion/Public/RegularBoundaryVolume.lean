import RitzPk.Completion.Geometry.BoundaryTube
import RitzPk.Completion.Geometry.FixedChartTopology
import RitzMain.Realization.PhysicalSectionSimilarity

/-!
# Linear inner boundary volume for every supplied fixed realization

A physical frontier witness may lie outside the chosen cell. First
move it to the physical cell frontier, then pull that witness back by
the cell's own bi-Lipschitz chart. On a reference simplex, deleting a
homothetic inner copy costs at most a constant times the thickness.
This avoids any global inverse chart, one-sided graph or regular-open
assumption on the supplied physical domain.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.RegularBoundaryVolume
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open Set Metric MeasureTheory RitzPk.Completion.Geometry
open scoped Topology Classical NNReal ENNReal

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- Any point within distance H of the contracted copy is still an
interior point when the reference inball is contracted to radius 2H. -/
private theorem deep {S : Set (E d)} (hc : Convex ℝ S)
    {c : E d} {r : ℝ} (hr : 0 < r) (hb : ball c r ⊆ S)
    {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    {x : E d} (hx : x ∈ S) {y : E d}
    (h : dist (physicalSectionScale (t • c) (1-t) x) y < t*r) :
    y ∈ interior S := by
  let u := physicalSectionScale (t • c) (1-t) x
  let z := c + t⁻¹ • (y-u)
  have hz : z ∈ ball c r := by
    rw [mem_ball,dist_eq_norm]
    unfold z
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht),
      ← dist_eq_norm,inv_mul_eq_div,div_lt_iff₀ ht,dist_comm,mul_comm r t]
    exact h
  have he : t • z + (1-t) • x = y := by
    unfold z
    rw [smul_add,smul_smul,mul_inv_cancel₀ ht.ne',one_smul]
    unfold u physicalSectionScale
    abel
  rw [← he]
  exact hc.combo_interior_self_mem_interior
    (interior_maximal hb isOpen_ball hz) hx ht (sub_pos.mpr ht').le (by ring)

/-- No measurability of the test set U is required. -/
theorem convex_layer (S : Set (E d)) (hs : IsCompact S) (hc : Convex ℝ S)
    (hn : (interior S).Nonempty) :
    ∃ B : ℝ, 0 < B ∧ ∀ H : ℝ, 0 < H → ∀ U : Set (E d), U ⊆ S →
      (∀ x ∈ U, ∃ y, y ∉ interior S ∧ dist x y ≤ H) → volume.real U ≤ B * H := by
  obtain ⟨c,hc'⟩ := hn
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hc')
  let V := volume.real S
  have hv : 0 ≤ V := ENNReal.toReal_nonneg
  let D := (d : ℝ)+1
  have hd : 0 < D := by unfold D; positivity
  refine ⟨(D*(V+1))*(2/r),by positivity,?_⟩
  intro H hH U hU hnear
  let t := 2*H/r
  have ht : 0 < t := by unfold t; positivity
  have htr : t*r = 2*H := div_mul_cancel₀ _ hr.ne'
  have he : (D*(V+1))*(2/r)*H = (D*(V+1))*t := by unfold t; ring
  rw [he]
  have hle : V ≤ D*(V+1) := by
    have hD : 1 ≤ D := le_add_of_nonneg_left (Nat.cast_nonneg d)
    exact (show V ≤ V+1 by linarith).trans (le_mul_of_one_le_left (by linarith) hD)
  by_cases hsmall : t < 1
  · let T := physicalSectionScale (t • c) (1-t) '' S
    have hT : IsCompact T := hs.image (show Continuous (physicalSectionScale (t • c) (1-t)) from
      by unfold physicalSectionScale; fun_prop)
    have hTS : T ⊆ S := by
      rintro _ ⟨x,hx,rfl⟩
      apply interior_subset
      exact deep hc hr hb ht hsmall hx (by rw [dist_self]; exact mul_pos ht hr)
    have hdis : AEDisjoint volume U T := by
      have h0 : U ∩ T = ∅ := by
        apply Set.not_nonempty_iff_eq_empty.mp
        rintro ⟨_,hu,x,hx,rfl⟩
        obtain ⟨y,hy,hdist⟩ := hnear _ hu
        apply hy
        apply deep hc hr hb ht hsmall hx
        rw [htr]
        exact hdist.trans_lt (by linarith)
      change volume (U ∩ T) = 0
      rw [h0,measure_empty]
    have hsum : volume.real (U ∪ T) ≤ volume.real S :=
      measureReal_mono (union_subset hU hTS) hs.measure_lt_top.ne
    rw [measureReal_union₀ hT.measurableSet.nullMeasurableSet hdis
      (hs.isBounded.subset hU).measure_lt_top.ne hT.measure_lt_top.ne] at hsum
    have hvol : volume.real T = (1-t)^d*V :=
      volume_real_physicalSectionScale_image _ (sub_pos.mpr hsmall) hs
    have hbern : 1 - (d : ℝ)*t ≤ (1-t)^d := by
      simpa only [sub_eq_add_neg,mul_neg] using
        (one_add_mul_le_pow (a := -t) (by linarith) d)
    have h1 : volume.real U ≤ (d : ℝ)*V*t := by
      change volume.real U + volume.real T ≤ V at hsum
      rw [hvol] at hsum
      linarith only [hsum,mul_le_mul_of_nonneg_right hbern hv]
    exact h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (by unfold D; linarith) (by linarith) hv hd.le) ht.le)
  · exact (measureReal_mono hU hs.measure_lt_top.ne).trans
      (hle.trans (le_mul_of_one_le_right (by positivity) (le_of_not_gt hsmall)))

/-- A nearby physical frontier point produces a reference witness in
the *same* cell, including when the physical point is on a crack. -/
theorem pull_witness (R : FixedRealization Ω) (i : Fin R.mesh.n)
    {x : E d} (hx : x ∈ (R.mesh.T i).refCell)
    {z : E d} (hz : z ∈ frontier (Ω : Set (E d))) :
    ∃ y, y ∉ interior (R.mesh.T i).refCell ∧
      dist x y ≤ dist ((R.mesh.T i).forward x) z * R.chartBound i := by
  let T := R.mesh.T i
  let u := T.forward x
  have hu : u ∈ T.cell := T.mapsForward hx
  have hn : z ∉ interior T.cell := by
    rw [Ω.isOpen.frontier_eq] at hz
    exact fun h => hz.2 (R.mesh.interiorsFit i h)
  have hw : ∃ w ∈ T.cell, w ∉ interior T.cell ∧ dist u w ≤ dist u z := by
    by_cases h : z ∈ T.cell
    · exact ⟨z,h,hn,le_rfl⟩
    have hp : T.cell ≠ univ := fun he => h (he.symm ▸ mem_univ z)
    obtain ⟨w,hw,hd⟩ := exists_mem_frontier_infDist_compl_eq_dist hu hp
    have hw' : w ∈ T.cell := T.compactCell.isClosed.closure_eq ▸ frontier_subset_closure hw
    refine ⟨w,hw',hw.2,?_⟩
    rw [← hd]
    exact infDist_le_dist_of_mem h
  obtain ⟨w,hw,hout,huw⟩ := hw
  refine ⟨T.inverse w,?_,?_⟩
  · intro hy
    have hmem := FixedChart.maps_referenceInterior R.mesh R.faceToFace R.boundaryFitted i hy
    change T.forward (T.inverse w) ∈ interior T.cell at hmem
    rw [T.rightInverse hw] at hmem
    exact hout hmem
  · have h := ((R.chartBiLipschitz i).2 _ hx _ (T.mapsInverse hw)).1
    change dist x (T.inverse w) / R.chartBound i ≤ dist u (T.forward (T.inverse w)) at h
    rw [T.rightInverse hw] at h
    exact (div_le_iff₀ (R.chartBiLipschitz i).1).mp (h.trans huw)

theorem cell_layer (R : FixedRealization Ω) (i : Fin R.mesh.n) :
    ∃ B : ℝ, 0 < B ∧ ∀ H : ℝ, 0 < H → ∀ S : Set (E d), S ⊆ (R.mesh.T i).cell →
      (∀ x ∈ S, ∃ z ∈ frontier (Ω : Set (E d)), dist x z ≤ H) →
      (volume S).toReal ≤ B * H := by
  let T := R.mesh.T i
  have hc : IsCompact T.refCell ∧ Convex ℝ T.refCell ∧ (interior T.refCell).Nonempty := by
    change IsCompact (R.mesh.T i).refCell ∧ Convex ℝ (R.mesh.T i).refCell ∧
      (interior (R.mesh.T i).refCell).Nonempty
    rw [← FixedChart.referenceBasis_hull]
    exact ⟨affineBasisHull_isCompact _,convex_convexHull ℝ _,affineBasisHull_interior_nonempty _⟩
  obtain ⟨B,hB,hvol⟩ := convex_layer T.refCell hc.1 hc.2.1 hc.2.2
  let L := R.chartBound i
  have hL : 0 < L := (R.chartBiLipschitz i).1
  let K : ℝ≥0 := ⟨L,hL.le⟩
  refine ⟨L^d*B*L,by positivity,?_⟩
  intro H hH S hs hw
  let U := T.refCell ∩ T.forward ⁻¹' S
  have hU : U ⊆ T.refCell := inter_subset_left
  have hnear (x : E d) (hx : x ∈ U) : ∃ y, y ∉ interior T.refCell ∧ dist x y ≤ H*L := by
    obtain ⟨z,hz,hxz⟩ := hw _ hx.2
    obtain ⟨y,hy,hxy⟩ := pull_witness R i hx.1 hz
    exact ⟨y,hy,hxy.trans (mul_le_mul_of_nonneg_right hxz hL.le)⟩
  have hs' : S ⊆ T.forward '' U := by
    intro y hy
    have hx := T.rightInverse (hs hy)
    exact ⟨T.inverse y,⟨T.mapsInverse (hs hy),show T.forward (T.inverse y) ∈ S by
      rw [hx]; exact hy⟩,hx⟩
  have hK : LipschitzOnWith K T.forward U :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => ((R.chartBiLipschitz i).2 x hx.1 y hy.1).2
  have hv : volume U ≠ ⊤ := (T.boundedRef.subset hU).measure_lt_top.ne
  have ht := (measure_mono hs').trans (CoordinateNecessity.lipschitzOn_volume_image_le hK)
  have hfinite : (K:ℝ≥0∞)^d * volume U ≠ ⊤ := ENNReal.mul_ne_top (by simp) hv
  have ht' := ENNReal.toReal_mono hfinite ht
  rw [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.coe_toReal] at ht'
  change (volume S).toReal ≤ L^d * volume.real U at ht'
  exact ht'.trans ((mul_le_mul_of_nonneg_left (hvol _ (mul_pos hH hL) U hU hnear)
    (pow_nonneg hL.le d)).trans_eq (by ring))

theorem linear (R : FixedRealization Ω) : LinearLayerVolume Ω := by
  choose B hB hvol using cell_layer R
  have hp : 0 ≤ ∑ i, B i := Finset.sum_nonneg fun i _ => (hB i).le
  refine ⟨(∑ i, B i)+1,by linarith,?_⟩
  intro H hH S hs hw
  let U := fun i => S ∩ (R.mesh.T i).cell
  have hcover : S ⊆ ⋃ i, U i := by
    intro x hx
    have h := hs hx
    rw [R.mesh.cover] at h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨i,hx,hi⟩
  have hfin (i : Fin R.mesh.n) : volume (U i) ≠ ⊤ :=
    ((R.mesh.T i).compactCell.isBounded.subset inter_subset_right).measure_lt_top.ne
  have hf (s : Finset (Fin R.mesh.n)) : (∑ i ∈ s, volume (U i)) ≠ ⊤ := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact ENNReal.add_ne_top.mpr ⟨hfin i,ih⟩
  have hb : volume (⋃ i, U i) ≤ ∑ i, volume (U i) := by
    have hi : volume (⋃ i, U i) ≤ ∑' i, volume (U i) := measure_iUnion_le U
    simpa only [tsum_fintype] using hi
  have h := ENNReal.toReal_mono (hf Finset.univ) ((measure_mono hcover).trans hb)
  rw [ENNReal.toReal_sum (fun i _ => hfin i)] at h
  refine h.trans ?_
  calc
    _ ≤ ∑ i, B i * H := Finset.sum_le_sum (fun i _ =>
      hvol i H hH (U i) inter_subset_right (fun _ hx => hw _ hx.1))
    _ = (∑ i, B i) * H := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hH.le

end RitzPk.Completion.Public.RegularBoundaryVolume
