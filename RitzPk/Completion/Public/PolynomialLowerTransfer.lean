import RitzPk.Completion.Public.PolynomialLowerTaylor
import RitzPk.Completion.Public.PolynomialAffineError
import RitzPk.Completion.Public.PolynomialTaylorTransfer

/-! P05. Only cells on which the chart really bends pay a fine scale.
The linear interpolation of affine data is exact for all positive q.
On every other child use its own diameter before comparing to δ. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.NodalImage
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open RitzPk.Completion.Geometry PersistentFixed FaithfulLift Set Metric MeasureTheory Filter
open scoped Classical NNReal Topology

variable {d q : ℕ} {Ω : TopologicalSpace.Opens (E d)} {R : FixedRealization Ω}
open RitzPk.Completion.Geometry.FixedChart

def FineCurved (M : MappedMesh Ω) (up h : ℝ) : Prop :=
  ∀ i, M.WholeMapAffine i ∨ diam (M.T i).refCell ≤ up*h

set_option maxHeartbeats 1900000 in
theorem lower_chart (hd : 0 < d) (hq : 2 ≤ q) (ht : TaylorCharts R (q-1))
    {κ up L : ℝ} (hκ : 0 < κ) (hup : 0 < up) (hL : 0 < L) :
    ∃ (A : ℝ) (F I : ℕ → ℝ), 0 < A ∧ (∀ j, 0 < F j) ∧ (∀ j, 0 < I j) ∧
      ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ S : RawSubdivision R,
        RefShape S.mesh κ → FineCurved S.mesh up h →
        ChartErrorPower S.mesh (q-1) q A h ∧
          ∀ Y : Stage S.realization q, Y.mesh.MetricBounds L → DerivativeBounds Y F I := by
  have hq' : 0 < q := by omega
  obtain ⟨A,δ,hA,hδ,happ⟩ := ht
  obtain ⟨C,hC,hnode⟩ := canonical_node_rates (d := d) hq'
  obtain ⟨I,hI,hinv⟩ := stage_inverse_rates (d := d) hd hq' hL
  obtain ⟨B,hB,hb⟩ := AffineSimplexNormalization.exists_uniform_normalization
    hd (FixedGrid.canonicalBasis d) κ hκ
  let D := commonChartBound R
  have hD : 0 < D := commonChartBound_pos R
  let c (j : ℕ) := A+A*C j*B^j
  have hc (j : ℕ) : 0 < c j :=
    add_pos hA (mul_pos (mul_pos hA (hC j)) (pow_pos hB _))
  let F (j : ℕ) := (D+c j) * (B*D*2)^j
  let a := c 1 * up^(q-1)
  have ha : 0 < a := mul_pos (hc 1) (pow_pos hup _)
  refine ⟨max a (a*up),F,I,ha.trans_le (le_max_left _ _),?_,hI,?_⟩
  · intro j
    have hp : 0 < B*D*2 := mul_pos (mul_pos hB hD) (by norm_num)
    exact mul_pos (add_pos hD (hc j)) (pow_pos hp j)
  have hsmall : ∀ᶠ h : ℝ in 𝓝[>] 0, up*h < min δ 1 := by
    have ht : Tendsto (fun h : ℝ => up*h) (𝓝[>] 0) (𝓝 0) := by
      have ht' : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
        continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simpa only [mul_zero] using ht'.const_mul up
    exact ht.eventually (gt_mem_nhds (lt_min hδ zero_lt_one))
  filter_upwards [hsmall,self_mem_nhdsWithin] with h hh hpos
  intro S hs hm
  let H (i : Fin S.mesh.n) := diam (S.mesh.T i).refCell
  have hh' : 0 < h := hpos
  have hshape (i : Fin S.mesh.n) :
      0 < H i ∧ AffineControl (toRaw S.mesh i) (H i) B := by
    let b := CompatibleNodal.referenceBasis S.mesh i
    have he : affineBasisHull b = (S.mesh.T i).refCell :=
      CompatibleNodal.referenceBasis_hull S.mesh i
    have hp : 0 < physicalInradius (affineBasisHull b) := by rw [he]; exact (hs i).1
    have hratio : diam (affineBasisHull b)/physicalInradius (affineBasisHull b) ≤ κ :=
      by rw [he]; exact (hs i).2
    have hd' := (AffineSimplexNormalization.physical_ball_of_shape hd b hκ hp hratio).1
    have ha := hb b hp hratio
    rw [he] at hd' ha
    exact ⟨hd',ha⟩
  have cell (i : Fin S.mesh.n) :
      (∀ x ∈ (S.mesh.T i).refCell, ∀ y ∈ (S.mesh.T i).refCell,
        dist (poly S.mesh q i x - (S.mesh.T i).forward x)
          (poly S.mesh q i y - (S.mesh.T i).forward y) ≤ a*h^(q-1)*dist x y) ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ q → ∀ x ∈ (S.mesh.T i).refCell,
        ‖iteratedFDeriv ℝ j (poly S.mesh q i) x‖ ≤ D+c j := by
    rcases hm i with hf | hf
    · obtain ⟨heq,hb'⟩ := affine_error S i hq' hf
      constructor
      · intro x hx y hy
        rw [heq hx,heq hy,sub_self,sub_self,dist_self]
        exact mul_nonneg (mul_nonneg ha.le (pow_nonneg hh'.le _)) dist_nonneg
      · intro j hj hj' x hx
        exact (hb' j hj hj' x hx).trans (le_add_of_nonneg_right (hc j).le)
    have hmodel : ModelOn (S.mesh.T i).forward (S.mesh.T i).refCell (q-1) A (H i) := by
      rw [S.forward_eq]
      obtain ⟨y,hy⟩ := S.mesh.interiorsNonempty i
      have hn : (S.mesh.T i).refCell.Nonempty :=
        ⟨_,(S.mesh.T i).mapsInverse (interior_subset hy)⟩
      refine happ (S.parent i) _ (S.referenceInto i) ?_ hn
        (hf.trans (hh.le.trans (min_le_left _ _)))
      rw [S.mesh.refSimplex]
      exact convex_convexHull ℝ _
    obtain ⟨he,hj⟩ := local_lower_error S.mesh i hq hA hB hC hnode (hshape i).1
      (hf.trans (hh.le.trans (min_le_right _ _))) (hshape i).2 hmodel
    constructor
    · intro x hx y hy
      apply (he x hx y hy).trans
      have hpow := pow_le_pow_left₀ (hshape i).1.le hf (q-1)
      rw [mul_pow] at hpow
      refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
      have hc1 : A+A*C 1*B = c 1 := by simp only [c,pow_one]
      rw [hc1]
      exact (mul_le_mul_of_nonneg_left hpow (hc 1).le).trans_eq
        (mul_assoc (c 1) (up^(q-1)) (h^(q-1))).symm
    · intro j h₁ h₂ x hx
      exact (hj j h₁ h₂ x hx).trans (le_add_of_nonneg_left hD.le)
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i x hx
    rcases hm i with hf | hf
    · rw [(affine_error S i hq' hf).1 hx,dist_self]
      exact mul_nonneg (ha.le.trans (le_max_left _ _)) (pow_nonneg hh'.le _)
    let b := CompatibleNodal.referenceBasis S.mesh i
    let v : BaryIndex d q := (massExponentEquiv d q).symm ⟨fun _ => 0,by simp⟩
    let z := latticeNode b v
    have hz : z ∈ (S.mesh.T i).refCell :=
      (CompatibleNodal.referenceBasis_hull S.mesh i).subset (latticeNode_mem b hq' v)
    have he := (cell i).1 x hx z hz
    have heq : poly S.mesh q i z = (S.mesh.T i).forward z := poly_node S.mesh hq' i v
    rw [heq,sub_self,dist_zero_right,← dist_eq_norm] at he
    have hd' := (dist_le_diam_of_mem (Host.chart_ref_compact (S.mesh.T i)).isBounded hx hz).trans hf
    calc
      _ ≤ _ := he
      _ ≤ a*h^(q-1)*(up*h) :=
        mul_le_mul_of_nonneg_left hd' (mul_nonneg ha.le (pow_nonneg hh'.le _))
      _ = (a*up)*h^((q-1)+1) := by rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hh'.le _)
  · intro i x hx y hy
    exact ((cell i).1 x hx y hy).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hh'.le _)) dist_nonneg)
  · intro Y hy
    refine ⟨?_,hinv Y hy⟩
    intro j hj hj' i x hx
    exact forward_scale S i Y hB (hshape i).2 (add_pos hD (hc j)) j
      ((cell i).2 j hj hj') x hx

end RitzPk.Completion.Public.PolynomialHistory.NodalImage
