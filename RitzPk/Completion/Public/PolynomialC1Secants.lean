import RitzPk.Completion.Public.PolynomialTaylorBounds
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Uniformly small nodal secants under C¹ regularity alone

For any fixed polynomial degree at least one, subtract a tangent
affine map on each raw child. The residual values are bounded by the
local derivative oscillation times that child's reference diameter.
The canonical node estimate costs the reciprocal of the same diameter.
No Taylor polynomial of degree greater than one or power modulus of
the original derivative is needed.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.NodalImage
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open RitzPk.Completion.Geometry
open RitzPk.Completion.Geometry.PersistentFixed RitzPk.Completion.Geometry.FixedChart
open Set Metric Filter
open scoped Classical Topology NNReal

variable {d q : ℕ} {Ω : TopologicalSpace.Opens (E d)}

namespace C1

/-- A child can be arbitrarily small compared with the current maximum.
The old parent derivative is compared only on that one child. -/
theorem tangent {K : Set (E d)} (F : E d → E d) (hq : 0 < q) {a : ℝ} (ha : 0 ≤ a)
    (hc : Convex ℝ K) (hb : Bornology.IsBounded K) (hn : K.Nonempty)
    (hd : ∀ x ∈ K, DifferentiableAt ℝ F x)
    (ho : ∀ x ∈ K, ∀ y ∈ K, ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ a) :
    ∃ p : E d → E d, VectorPolynomial q p ∧
      (∀ x ∈ K, dist (F x) (p x) ≤ a * diam K) ∧
      ∀ x ∈ K, ∀ y ∈ K, dist (p x-F x) (p y-F y) ≤ a * dist x y := by
  obtain ⟨z,hz⟩ := hn
  let D := fderiv ℝ F z
  let b := F z - D z
  let p : E d → E d := fun x => b + D x
  have he : p z = F z := sub_add_cancel _ _
  have hs (x : E d) (hx : x ∈ K) (y : E d) (hy : y ∈ K) :
      dist (p x-F x) (p y-F y) ≤ a * dist x y := by
    have hr (t : E d) (ht : t ∈ K) :
        HasFDerivWithinAt (fun u => p u-F u) (D-fderiv ℝ F t) K t :=
      ((D.hasFDerivAt.const_add b).sub (hd t ht).hasFDerivAt).hasFDerivWithinAt
    simpa only [dist_eq_norm] using
      hc.norm_image_sub_le_of_norm_hasFDerivWithin_le hr (fun t ht => ho z hz t ht) hy hx
  refine ⟨p,?_,?_,hs⟩
  · intro t
    exact totalDegreeSpace_mono hq (affine_mem_totalDegree_one (b t)
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) t).comp D))
  · intro x hx
    have hw := hs x hx z hz
    rw [he,sub_self,dist_zero_right,← dist_eq_norm,dist_comm (p x)] at hw
    exact hw.trans (mul_le_mul_of_nonneg_left (dist_le_diam_of_mem hb hx hz) ha)

/-- The node budget is used only at order one. -/
theorem canonical_secant {C : ℕ → ℝ} (hr : NodeRates d q C)
    {f : E d → E d} (hf : VectorPolynomial q f)
    (hb : ∀ b : BaryIndex d q, ‖f (latticeNode (FixedGrid.canonicalBasis d) b)‖ ≤ 1)
    {x y : E d} (hx : x ∈ affineBasisHull (FixedGrid.canonicalBasis d))
    (hy : y ∈ affineBasisHull (FixedGrid.canonicalBasis d)) :
    dist (f x) (f y) ≤ C 1 * dist x y := by
  have hcv : Convex ℝ (affineBasisHull (FixedGrid.canonicalBasis d)) := convex_convexHull ℝ _
  have hd (z : E d) (hz : z ∈ affineBasisHull (FixedGrid.canonicalBasis d)) :
      ‖fderiv ℝ f z‖ ≤ C 1 := by
    simpa only [norm_iteratedFDeriv_one] using hr f hf hb 1 z hz
  simpa only [dist_eq_norm] using
    hcv.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z _ => (hf.smooth.differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt) hd hy hx

theorem inverse_dist {e : E d ≃ᵃ[ℝ] E d} {H B : ℝ} (hh : 0 < H) (hb : 0 < B)
    (he : AffineControl e H B) (x y : E d) :
    dist (e.symm x) (e.symm y) ≤ (B/H) * dist x y := by
  have hl := (he (e.symm x) (e.symm y)).1
  rw [e.apply_symm_apply,e.apply_symm_apply] at hl
  calc
    _ = B/H * (H/B * dist (e.symm x) (e.symm y)) := by
      field_simp [hh.ne',hb.ne'] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (div_pos hb hh).le

/-- The reference diameter cancels before taking any maximum. -/
theorem cell (M : MappedMesh Ω) (i : Fin M.n) (hq : 0 < q)
    {a B : ℝ} (ha : 0 < a) (hB : 0 < B)
    {C : ℕ → ℝ} (hC : 0 < C 1) (hr : NodeRates d q C)
    (hh : 0 < diam (M.T i).refCell)
    (he : AffineControl (toRaw M i) (diam (M.T i).refCell) B)
    (hd : ∀ x ∈ (M.T i).refCell, DifferentiableAt ℝ (M.T i).forward x)
    (ho : ∀ x ∈ (M.T i).refCell, ∀ y ∈ (M.T i).refCell,
      ‖fderiv ℝ (M.T i).forward x - fderiv ℝ (M.T i).forward y‖ ≤ a) :
    ∀ x ∈ (M.T i).refCell, ∀ y ∈ (M.T i).refCell,
      dist (poly M q i x - (M.T i).forward x) (poly M q i y - (M.T i).forward y) ≤
        a * (1 + C 1 * B) * dist x y := by
  let H := diam (M.T i).refCell
  have hH : 0 < H := hh
  have hc : Convex ℝ (M.T i).refCell := by
    rw [M.refSimplex]
    exact convex_convexHull ℝ _
  obtain ⟨u,hu⟩ := M.interiorsNonempty i
  have hn : (M.T i).refCell.Nonempty := ⟨_,(M.T i).mapsInverse (interior_subset hu)⟩
  obtain ⟨p,hp,hv,hs⟩ := tangent (M.T i).forward hq ha.le hc (M.T i).boundedRef hn hd ho
  have hscale : 0 < a * H := mul_pos ha hH
  obtain ⟨f,hf,hf₁,hrepr⟩ := normalized_remainder M i hq hp hscale hv
  let g := f ∘ (toRaw M i).symm
  have hdecomp (x : E d) : poly M q i x - (M.T i).forward x =
      (p x - (M.T i).forward x) + (a*H) • g x := by
    rw [hrepr]
    dsimp only [g]
    abel
  intro x hx y hy
  have hg : dist (g x) (g y) ≤ C 1 * (B/H * dist x y) :=
    (canonical_secant hr hf hf₁ (toRaw_into M i hx) (toRaw_into M i hy)).trans
      (mul_le_mul_of_nonneg_left (inverse_dist hH hB he x y) hC.le)
  have hscaled : dist ((a*H) • g x) ((a*H) • g y) ≤ (a*H) * (C 1 * (B/H * dist x y)) := by
    rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hscale,← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left hg hscale.le
  rw [hdecomp x,hdecomp y]
  apply (dist_add_add_le _ _ _ _).trans
  apply (add_le_add (hs x hx y hy) hscaled).trans_eq
  field_simp [hH.ne'] <;> ring

/-- Choose the small scale for all parents before choosing any raw
subdivision. The derivative oscillation is measured in parent coordinates. -/
theorem oscillation (R : FixedRealization Ω)
    (hc : ∀ i, ∀ x ∈ (R.mesh.T i).refCell, ContDiffAt ℝ 1 (R.mesh.T i).forward x)
    (D : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ i, ∀ x ∈ (R.mesh.T i).refCell, ∀ y ∈ (R.mesh.T i).refCell,
      dist x y ≤ D*h →
      ‖fderiv ℝ (R.mesh.T i).forward x - fderiv ℝ (R.mesh.T i).forward y‖ ≤ a := by
  have ht : Tendsto (fun h : ℝ => D*h) (𝓝[>] 0) (𝓝 0) := by
    have ht' : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
      continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero] using ht'.const_mul D
  apply Filter.eventually_all.mpr
  intro i
  have hd : ContinuousOn (fderiv ℝ (R.mesh.T i).forward) (R.mesh.T i).refCell := by
    intro x hx
    have h : ContDiffAt ℝ (↑(0+1 : ℕ)) (R.mesh.T i).forward x := by simpa using hc i x hx
    exact (HigherHolder.derivative (n := 0) h).continuousAt.continuousWithinAt
  have hu := (Host.chart_ref_compact (R.mesh.T i)).uniformContinuousOn_of_continuous hd
  obtain ⟨r,hr,hmod⟩ := Metric.uniformContinuousOn_iff.mp hu a ha
  filter_upwards [ht.eventually (Iio_mem_nhds hr)] with h hh x hx y hy hxy
  simpa only [dist_eq_norm] using (hmod x hx y hy (hxy.trans_lt hh)).le

end C1

set_option maxHeartbeats 1000000 in
theorem c1_secants (hd : 0 < d) (hq : 0 < q) (R : FixedRealization Ω)
    (hc : ∀ i, ∀ x ∈ (R.mesh.T i).refCell, ContDiffAt ℝ 1 (R.mesh.T i).forward x)
    {κ up : ℝ} (hk : 0 < κ) (hu : 0 < up) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ S : RawSubdivision R,
      RefShape S.mesh κ → S.mesh.maxDiameter ≤ up*h → ChartSecants S.mesh q ε 1 := by
  obtain ⟨C,hC,hnode⟩ := canonical_node_rates (d := d) hq
  obtain ⟨B,hB,hb⟩ := AffineSimplexNormalization.exists_uniform_normalization
    hd (FixedGrid.canonicalBasis d) κ hk
  let D := commonChartBound R
  have hD : 0 < D := commonChartBound_pos R
  intro ε hε
  let a := ε / (1 + C 1 * B)
  have hpos : 0 < 1 + C 1 * B := add_pos zero_lt_one (mul_pos (hC 1) hB)
  have ha : 0 < a := div_pos hε hpos
  have hae : a * (1 + C 1 * B) = ε := div_mul_cancel₀ _ hpos.ne'
  filter_upwards [C1.oscillation R hc (D*up) ha] with h hosc
  intro S hs hm i x hx y hy
  let b := CompatibleNodal.referenceBasis S.mesh i
  have he : affineBasisHull b = (S.mesh.T i).refCell :=
    CompatibleNodal.referenceBasis_hull S.mesh i
  have hp : 0 < physicalInradius (affineBasisHull b) := by rw [he]; exact (hs i).1
  have hshape : diam (affineBasisHull b) / physicalInradius (affineBasisHull b) ≤ κ :=
    by rw [he]; exact (hs i).2
  have hh := (AffineSimplexNormalization.physical_ball_of_shape hd b hk hp hshape).1
  have hmap := hb b hp hshape
  rw [he] at hh hmap
  have hsize : diam (S.mesh.T i).refCell ≤ D*up*h := by
    rw [mul_assoc]
    exact (S.reference_diameter_le i).trans (mul_le_mul_of_nonneg_left hm hD.le)
  have hdif (z : E d) (hz : z ∈ (S.mesh.T i).refCell) :
      DifferentiableAt ℝ (S.mesh.T i).forward z := by
    rw [S.forward_eq i]
    exact (hc (S.parent i) z (S.referenceInto i hz)).differentiableAt one_ne_zero
  have hvar (u : E d) (hu' : u ∈ (S.mesh.T i).refCell)
      (v : E d) (hv : v ∈ (S.mesh.T i).refCell) :
      ‖fderiv ℝ (S.mesh.T i).forward u - fderiv ℝ (S.mesh.T i).forward v‖ ≤ a := by
    rw [S.forward_eq i]
    exact hosc (S.parent i) u (S.referenceInto i hu') v (S.referenceInto i hv)
      ((dist_le_diam_of_mem (S.mesh.T i).boundedRef hu' hv).trans hsize)
  rw [one_pow,mul_one,← hae]
  exact C1.cell S.mesh i hq ha hB (hC 1) hnode hh hmap hdif hvar x hx y hy

end RitzPk.Completion.Public.PolynomialHistory.NodalImage
