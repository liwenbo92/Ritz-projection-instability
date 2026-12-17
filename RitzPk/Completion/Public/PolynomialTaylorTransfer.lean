import RitzPk.Completion.Public.PolynomialTaylorBounds

/-! The estimates at all actual dyadic scales follow from finitely
many original-chart Taylor estimates, independently of insertions. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.NodalImage
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open RitzPk.Completion.Geometry PersistentFixed FixedChart Set Metric Filter
open scoped Classical Topology NNReal

variable {d q : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {P : BoundaryPresentation Ω q} {T : ReconstructedBoundaryReference P}

set_option maxHeartbeats 1600000 in
theorem TaylorCharts.raw {R : FixedRealization Ω} (hd : 0 < d) (hq : 0 < q)
    (hT : TaylorCharts R q) : RawEstimates R q := by
  intro κ up L hκ hup hL
  obtain ⟨A,δ,hA,hδ,happ⟩ := hT
  obtain ⟨C,hC,hnode⟩ := canonical_node_rates (d := d) hq
  obtain ⟨I,hI,hinv⟩ := stage_inverse_rates (d := d) hd hq hL
  obtain ⟨B,hB,hb⟩ := AffineSimplexNormalization.exists_uniform_normalization
    hd (FixedGrid.canonicalBasis d) κ hκ
  let D := commonChartBound R
  have hD : 0 < D := commonChartBound_pos R
  let K := D*up
  have hK : 0 < K := mul_pos hD hup
  let c (j : ℕ) := A+A*C j*B^j
  have hc (j : ℕ) : 0 < c j :=
    add_pos hA (mul_pos (mul_pos hA (hC j)) (pow_pos hB _))
  let F (j : ℕ) := c j * (B*D*2)^j
  refine ⟨c 1*K^q,F,I,mul_pos (hc 1) (pow_pos hK _),?_,hI,?_⟩
  · intro j
    exact mul_pos (hc j) (pow_pos (by positivity) _)
  have hsmall : ∀ᶠ h : ℝ in 𝓝[>] 0, K*h < min δ 1 := by
    have ht : Tendsto (fun h : ℝ => K*h) (𝓝[>] 0) (𝓝 0) := by
      have ht' : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
        continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simpa only [mul_zero] using ht'.const_mul K
    exact ht.eventually (gt_mem_nhds (lt_min hδ zero_lt_one))
  filter_upwards [hsmall] with h hh
  intro S hs hm
  let H (i : Fin S.mesh.n) := diam (S.mesh.T i).refCell
  have hsize (i : Fin S.mesh.n) : H i ≤ K*h :=
    (S.reference_diameter_le i).trans (by
      dsimp only [K]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hm hD.le)
  have hshape (i : Fin S.mesh.n) :
      0 < H i ∧ AffineControl (toRaw S.mesh i) (H i) B := by
    let b := CompatibleNodal.referenceBasis S.mesh i
    have he : affineBasisHull b = (S.mesh.T i).refCell :=
      CompatibleNodal.referenceBasis_hull S.mesh i
    have hp : 0 < physicalInradius (affineBasisHull b) := by rw [he]; exact (hs i).1
    have hq' : diam (affineBasisHull b)/physicalInradius (affineBasisHull b) ≤ κ :=
      by rw [he]; exact (hs i).2
    have hd' := (AffineSimplexNormalization.physical_ball_of_shape hd b hκ hp hq').1
    have ha := hb b hp hq'
    rw [he] at hd' ha
    exact ⟨hd',ha⟩
  have hmodel (i : Fin S.mesh.n) :
      ModelOn (S.mesh.T i).forward (S.mesh.T i).refCell q A (H i) := by
    rw [S.forward_eq]
    obtain ⟨y,hy⟩ := S.mesh.interiorsNonempty i
    have hn : (S.mesh.T i).refCell.Nonempty :=
      ⟨_,(S.mesh.T i).mapsInverse (interior_subset hy)⟩
    refine happ (S.parent i) _ (S.referenceInto i) ?_ hn
      ((hsize i).trans (hh.le.trans (min_le_left _ _)))
    rw [S.mesh.refSimplex]
    exact convex_convexHull ℝ _
  have hcell (i : Fin S.mesh.n) := local_error S.mesh i hq hA hB hC hnode
    (hshape i).1 ((hsize i).trans (hh.le.trans (min_le_right _ _))) (hshape i).2 (hmodel i)
  constructor
  · intro i x hx y hy
    apply ((hcell i).1 x hx y hy).trans
    have hpow := pow_le_pow_left₀ (hshape i).1.le (hsize i) q
    rw [mul_pow] at hpow
    apply mul_le_mul_of_nonneg_right _ dist_nonneg
    rw [mul_assoc (c 1) (K^q)]
    have hc1 : c 1 = A+A*C 1*B := by simp only [c,pow_one]
    rw [← hc1]
    exact mul_le_mul_of_nonneg_left hpow (hc 1).le
  · intro Y hy
    refine ⟨?_,hinv Y hy⟩
    intro j hj hj' i x hx
    exact forward_scale S i Y hB (hshape i).2 (hc j) j ((hcell i).2 j hj hj') x hx

theorem TaylorCharts.secants (hd : 0 < d) (hq : 0 < q)
    (hT : TaylorCharts T.realization q) : SecantEstimates T :=
  TaylorCharts.raw hd hq hT

theorem TaylorCharts.localEstimates (hd : 0 < d) (hq : 0 < q)
    (hT : TaylorCharts T.realization q) : LocalEstimates T :=
  SecantEstimates.localEstimates hq (TaylorCharts.secants (T := T) hd hq hT)

end RitzPk.Completion.Public.PolynomialHistory.NodalImage
