import RitzPk.Completion.Public.PolynomialLowerTransfer
import RitzPk.Completion.Public.PolynomialModulusTaylor

/-!
# Transfer the actual volume modulus through degree-q interpolation

Both mesh branches use the original parent coordinates. A curved child
pays its own diameter before comparison with up*h. An affine child
has zero residual even if it is much larger. All constants, including
those for derivatives after the canonical reparametrization, are fixed
before the stage and the adaptive history.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.NodalImage
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open RitzPk.Completion.Geometry PersistentFixed FaithfulLift Set Metric MeasureTheory Filter
open RitzPk.Completion.Geometry.FixedChart
open scoped Classical NNReal Topology

variable {d q : ℕ} {Ω : TopologicalSpace.Opens (E d)} {R : FixedRealization Ω}

namespace VolumeOscillation

theorem child_model (hq : 1 ≤ q) (reg : ∀ i, RegularCellExtension (R.mesh.T i) q)
    {A : ℝ} (hb : ∀ i, ∀ j : ℕ, j ≤ q → ∀ x ∈ (R.mesh.T i).refCell,
      ‖iteratedFDeriv ℝ j (R.mesh.T i).forward x‖ ≤ A)
    (S : RawSubdivision R) (i : Fin S.mesh.n) (n : ℕ)
    {D up h : ℝ} (hD : 1 ≤ D) (hn : up ≤ 2^n) (hh : 0 ≤ h)
    (hw : 2^n*dilated R q D h ≤ 1)
    (hH : 0 < diam (S.mesh.T i).refCell)
    (hf : diam (S.mesh.T i).refCell ≤ up*h) (hu : up*h ≤ 1) :
    Model (S.mesh.T i).forward (S.mesh.T i).refCell q
      (2^n*dilated R q D h) (1+A) (diam (S.mesh.T i).refCell) := by
  rw [S.forward_eq]
  obtain ⟨y,hy⟩ := S.mesh.interiorsNonempty i
  have hne : (S.mesh.T i).refCell.Nonempty :=
    ⟨_,(S.mesh.T i).mapsInverse (interior_subset hy)⟩
  have hcv : Convex ℝ (S.mesh.T i).refCell := by
    rw [S.mesh.refSimplex]
    exact convex_convexHull ℝ _
  have hbd := (Host.chart_ref_compact (S.mesh.T i)).isBounded
  refine model_of_oscillation hq (fun x hx =>
    at_cell R reg (S.parent i) x (S.referenceInto i hx))
    (fun j hj x hx => hb (S.parent i) j hj x (S.referenceInto i hx))
    hcv hbd hne hH (hf.trans hu)
    (mul_nonneg (by positivity) (fullVolumeModulus_nonnegative R q (D*h))) hw ?_
  intro x hx z hz
  exact scaled_pair R reg (S.parent i) n hD hn hh (S.referenceInto i hx)
    (S.referenceInto i hz) ((dist_le_diam_of_mem hbd hx hz).trans hf)

/-- Only non-affine cells require a short path to a lattice node.
This does not require a bound on the maximum diameter of the mesh. -/
theorem from_secants (S : RawSubdivision R) (hq : 1 ≤ q)
    {a up h e : ℝ} (ha : 0 < a) (hh : 0 ≤ h) (he : 0 ≤ e)
    (hm : FineCurved S.mesh up h)
    (hs : ∀ i, ∀ x ∈ (S.mesh.T i).refCell, ∀ y ∈ (S.mesh.T i).refCell,
      dist (poly S.mesh q i x - (S.mesh.T i).forward x)
        (poly S.mesh q i y - (S.mesh.T i).forward y) ≤ a*e*dist x y) :
    ChartErrorMod S.mesh q (max a (a*up)) h e := by
  constructor
  · intro i x hx
    rcases hm i with hf | hf
    · rw [(affine_error S i hq hf).1 hx,dist_self]
      exact mul_nonneg (mul_nonneg (ha.le.trans (le_max_left _ _)) hh) he
    let b := CompatibleNodal.referenceBasis S.mesh i
    let v : BaryIndex d q := (massExponentEquiv d q).symm ⟨fun _ => 0,by simp⟩
    let z := latticeNode b v
    have hz : z ∈ (S.mesh.T i).refCell :=
      (CompatibleNodal.referenceBasis_hull S.mesh i).subset (latticeNode_mem b hq v)
    have hsec := hs i x hx z hz
    have heq : poly S.mesh q i z = (S.mesh.T i).forward z := poly_node S.mesh hq i v
    rw [heq,sub_self,dist_zero_right,← dist_eq_norm] at hsec
    have hd' := (dist_le_diam_of_mem (Host.chart_ref_compact (S.mesh.T i)).isBounded hx hz).trans hf
    calc
      _ ≤ _ := hsec
      _ ≤ a*e*(up*h) := mul_le_mul_of_nonneg_left hd' (mul_nonneg ha.le he)
      _ = (a*up)*h*e := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hh) he
  · intro i x hx y hy
    exact (hs i x hx y hy).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) he) dist_nonneg)

end VolumeOscillation

set_option maxHeartbeats 2200000 in
/-- The literal dilated full-volume error controls every admissible
subdivision on one positive tail. No smallness or derivative bound
on a family of interpolated charts is assumed. -/
theorem modulus_chart (hd : 0 < d) (hq : 1 ≤ q) (R : FixedRealization Ω)
    (reg : ∀ i, RegularCellExtension (R.mesh.T i) q)
    {D κ up L : ℝ} (hD : 1 ≤ D) (hκ : 0 < κ) (hup : 0 < up) (hL : 0 < L) :
    ∃ (A : ℝ) (F I : ℕ → ℝ), 0 < A ∧ (∀ j, 0 < F j) ∧ (∀ j, 0 < I j) ∧
      ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ S : RawSubdivision R,
        RefShape S.mesh κ → FineCurved S.mesh up h →
        ChartErrorMod S.mesh q A h (polynomialInterpolationError q (dilated R q D) h) ∧
          ∀ Y : Stage S.realization q, Y.mesh.MetricBounds L → DerivativeBounds Y F I := by
  have hq' : 0 < q := hq
  obtain ⟨n,hn⟩ := VolumeOscillation.dyadic_majorant up
  obtain ⟨J,hJ,hjet⟩ := VolumeOscillation.bounded_jets R reg
  obtain ⟨C,hC,hnode⟩ := canonical_node_rates (d := d) hq'
  obtain ⟨I,hI,hinv⟩ := stage_inverse_rates (d := d) hd hq' hL
  obtain ⟨B,hB,hb⟩ := AffineSimplexNormalization.exists_uniform_normalization
    hd (FixedGrid.canonicalBasis d) κ hκ
  let K := commonChartBound R
  have hK : 0 < K := commonChartBound_pos R
  let c (j : ℕ) := (1+J)+C j*B^j
  have hc (j : ℕ) : 0 < c j :=
    add_pos (add_pos_of_pos_of_nonneg zero_lt_one hJ) (mul_pos (hC j) (pow_pos hB _))
  let F (j : ℕ) := (K+c j)*(B*K*2)^j
  let a := (1+C 1*B)*(2:ℝ)^n*up^(q-1)
  have hbase : 0 < 1+C 1*B := add_pos zero_lt_one (mul_pos (hC 1) hB)
  have ha : 0 < a := mul_pos (mul_pos hbase (by positivity)) (pow_pos hup _)
  refine ⟨max a (a*up),F,I,ha.trans_le (le_max_left _ _),?_,hI,?_⟩
  · intro j
    have hp : 0 < B*K*2 := mul_pos (mul_pos hB hK) (by norm_num)
    exact mul_pos (add_pos hK (hc j)) (pow_pos hp j)
  have ht : Tendsto (fun h : ℝ => up*h) (𝓝[>] 0) (𝓝 0) := by
    have ht' : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
      continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero] using ht'.const_mul up
  have hw : Tendsto (fun h : ℝ => 2^n*dilated R q D h) (𝓝[>] 0) (𝓝 0) := by
    have hw' := (VolumeOscillation.dilated_tends_zero R reg D).const_mul ((2:ℝ)^n)
    simp only [mul_zero] at hw'
    exact hw'.mono_left nhdsWithin_le_nhds
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one),
    hw.eventually (gt_mem_nhds zero_lt_one),self_mem_nhdsWithin] with h hu hw' hpos
  intro S hs hm
  let H (i : Fin S.mesh.n) := diam (S.mesh.T i).refCell
  let W := 2^n*dilated R q D h
  let e := polynomialInterpolationError q (dilated R q D) h
  have hh : 0 < h := hpos
  have hω : 0 < dilated R q D h := VolumeOscillation.positive R q
    (mul_pos (zero_lt_one.trans_le hD) hh)
  have hW : 0 < W := mul_pos (by positivity) hω
  have he : 0 ≤ e := mul_nonneg (pow_nonneg hh.le _) hω.le
  have hshape (i : Fin S.mesh.n) :
      0 < H i ∧ AffineControl (toRaw S.mesh i) (H i) B := by
    let b := CompatibleNodal.referenceBasis S.mesh i
    have heq : affineBasisHull b = (S.mesh.T i).refCell :=
      CompatibleNodal.referenceBasis_hull S.mesh i
    have hp : 0 < physicalInradius (affineBasisHull b) := by rw [heq]; exact (hs i).1
    have hratio : diam (affineBasisHull b)/physicalInradius (affineBasisHull b) ≤ κ :=
      by rw [heq]; exact (hs i).2
    have hd' := (AffineSimplexNormalization.physical_ball_of_shape hd b hκ hp hratio).1
    have ha' := hb b hp hratio
    rw [heq] at hd' ha'
    exact ⟨hd',ha'⟩
  have cell (i : Fin S.mesh.n) :
      (∀ x ∈ (S.mesh.T i).refCell, ∀ y ∈ (S.mesh.T i).refCell,
        dist (poly S.mesh q i x - (S.mesh.T i).forward x)
          (poly S.mesh q i y - (S.mesh.T i).forward y) ≤ a*e*dist x y) ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ q → ∀ x ∈ (S.mesh.T i).refCell,
        ‖iteratedFDeriv ℝ j (poly S.mesh q i) x‖ ≤ K+c j := by
    rcases hm i with hf | hf
    · obtain ⟨heq,hb'⟩ := affine_error S i hq' hf
      constructor
      · intro x hx y hy
        rw [heq hx,heq hy,sub_self,sub_self,dist_self]
        exact mul_nonneg (mul_nonneg ha.le he) dist_nonneg
      · intro j hj hj' x hx
        exact (hb' j hj hj' x hx).trans (le_add_of_nonneg_right (hc j).le)
    have hmodel := VolumeOscillation.child_model hq reg hjet S i n hD hn hh.le hw'.le
      (hshape i).1 hf hu.le
    obtain ⟨hsec,hj⟩ := VolumeOscillation.interpolate S.mesh i hq hW hw'.le hB hC hnode
      (hshape i).1 (hf.trans hu.le) (hshape i).2 hmodel
    constructor
    · intro x hx y hy
      apply (hsec x hx y hy).trans
      refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
      calc
        _ ≤ (1+C 1*B)*W*(up*h)^(q-1) := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (hshape i).1.le hf (q-1)) (mul_pos hbase hW).le
        _ = a*e := by
          dsimp only [a,e,W,polynomialInterpolationError]
          rw [mul_pow]
          ring
    · intro j h₁ h₂ x hx
      exact (hj j h₁ h₂ x hx).trans (le_add_of_nonneg_left hK.le)
  refine ⟨VolumeOscillation.from_secants S hq ha hh.le he hm (fun i => (cell i).1),
    fun Y hy => ⟨?_,hinv Y hy⟩⟩
  intro j hj hj' i x hx
  exact forward_scale S i Y hB (hshape i).2 (add_pos hK (hc j)) j
    ((cell i).2 j hj hj') x hx

end RitzPk.Completion.Public.PolynomialHistory.NodalImage
