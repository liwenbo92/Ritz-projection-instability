import RitzPk.Completion.Geometry.HostChartTransport
import RitzPk.Completion.Geometry.HeightBestSelection
import RitzPk.Completion.Geometry.PrismGluing
import RitzPk.Completion.Geometry.SurfaceLip
import RitzMain.Geometry.FirstOrderRemainder
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# C¹ linearization on unchanged proxy cells

A fine chart has an affine parametrization in its original chart on the
closed reference simplex. Only the original forward map is differentiated.
The constant term in a Taylor polynomial is irrelevant to a Lipschitz
seminorm, so we use just the derivative composed with the reparametrization.
No shape control in fine reference coordinates is needed.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.PrismProxy
open RitzMain.Analysis.Sobolev Set Filter Metric CompatibleNodal
open scoped NNReal Topology

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}

/-- The original derivative oscillation tends to zero simultaneously
on all old cells at their respective inverse-chart radii. -/
theorem derivative_oscillation (Q : SurfaceP1Hierarchy D) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ m in atTop, ∀ j : Fin Q.initial.mesh.n,
      ∀ u ∈ (Q.initial.mesh.T j).refCell, ∀ v ∈ (Q.initial.mesh.T j).refCell,
        dist u v ≤ Q.initial.chartBound j * (Q.b * heightScale m) →
        ‖fderiv ℝ (Q.initial.mesh.T j).forward u -
          fderiv ℝ (Q.initial.mesh.T j).forward v‖ ≤ η / Q.initial.chartBound j := by
  apply Filter.eventually_all.mpr
  intro j
  let T := Q.initial.mesh.T j
  let L := Q.initial.chartBound j
  let R := Q.initial.regularCell j
  have hL : 0 < L := (Q.initial.chartBiLipschitz j).1
  have hd : ContinuousOn (fderiv ℝ T.forward) T.refCell :=
    (R.regular.continuousOn_fderiv_of_isOpen R.neighborhood_open le_rfl).mono R.contains
  have huc := (Host.chart_ref_compact T).uniformContinuousOn_of_continuous hd
  obtain ⟨δ,hδ,hmod⟩ := Metric.uniformContinuousOn_iff.mp huc (η/L) (div_pos hη hL)
  have ht : Tendsto (fun m => L * (Q.b * heightScale m)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (heightScale_tendsto_zero.const_mul Q.b).const_mul L
  filter_upwards [ht.eventually (Iio_mem_nhds hδ)] with m hm u hu v hv huv
  simpa only [dist_eq_norm] using (hmod u hu v hv (huv.trans_lt hm)).le

/-- A linear comparison map exists on each child, including at its
boundary. Physical distance controls the pullback in the *old* chart. -/
theorem eventually_linearization (Q : SurfaceP1Hierarchy D) {η : ℝ≥0} (hη : 0 < η) :
    ∀ᶠ m in atTop, ∀ i : Fin (Q.mesh m).n, ∃ A : E d →ᵃ[ℝ] E d,
      LipschitzOnWith η (fun x => x - A (((Q.mesh m).T i).inverse x))
        ((Q.mesh m).T i).cell := by
  have hη' : 0 < (η : ℝ) := hη
  filter_upwards [derivative_oscillation Q hη'] with m hm i
  let N := Q.mesh m
  let S := Q.unchanged m
  let j := S.parent i
  let T := Q.initial.mesh.T j
  let L := Q.initial.chartBound j
  let R := Q.initial.regularCell j
  have hL : 0 < L := (Q.initial.chartBiLipschitz j).1
  have hsub : (N.T i).cell ⊆ T.cell := (S.subdivision 1).subset i
  have hInv (x : E d) (hx : x ∈ (N.T i).cell) (y : E d) (hy : y ∈ (N.T i).cell) :
      dist (T.inverse x) (T.inverse y) ≤ L * dist x y :=
    (Host.closedCell_inverse_lipschitz T (Q.initial.chartBiLipschitz j)).dist_le_mul
      x (hsub hx) y (hsub hy)
  let K := S.reference i '' (N.T i).refCell
  have hchild : Convex ℝ (N.T i).refCell := by
    rw [N.refSimplex i]
    exact convex_convexHull ℝ _
  have hK : Convex ℝ K := hchild.affine_image (S.reference i)
  have hKt : K ⊆ T.refCell := by
    rintro _ ⟨u,hu,rfl⟩
    exact S.referenceInto i hu
  have hKp : MapsTo T.forward K (N.T i).cell := by
    rintro _ ⟨u,hu,rfl⟩
    change ((Q.initial.mesh.T (S.parent i)).forward ∘ S.reference i) u ∈ (N.T i).cell
    rw [← S.forwardIdentity i hu]
    exact (N.T i).mapsForward hu
  have hKr : MapsTo T.inverse (N.T i).cell K := by
    intro x hx
    exact ⟨_,(N.T i).mapsInverse hx,((S.subdivision 1).coordinate i x hx).symm⟩
  let p := T.inverse (physicalVertex N i 0)
  have hp : p ∈ K := hKr (physicalVertex_mem N i 0)
  let B := fderiv ℝ T.forward p
  let r : E d → E d := fun u => T.forward u - B u
  have hr (u : E d) (hu : u ∈ K) :
      HasFDerivWithinAt r (fderiv ℝ T.forward u - B) K u := by
    have hreg : ContDiffAt ℝ 1 T.forward u := by
      simpa using R.regular.contDiffAt (R.neighborhood_open.mem_nhds (R.contains (hKt hu)))
    exact ((hreg.differentiableAt one_ne_zero).hasFDerivAt.sub B.hasFDerivAt).hasFDerivWithinAt
  have hbound (u : E d) (hu : u ∈ K) :
      ‖fderiv ℝ T.forward u - B‖ ≤ (η : ℝ) / L := by
    apply hm j u (hKt hu) p (hKt hp)
    have hi := hInv _ (hKp hu) _ (hKp hp)
    rw [T.leftInverse (hKt hu),T.leftInverse (hKt hp)] at hi
    exact hi.trans (mul_le_mul_of_nonneg_left
      ((dist_le_diam_of_mem (N.T i).compactCell.isBounded (hKp hu) (hKp hp)).trans
        (Q.sizes m i).2) hL.le)
  let A := B.toLinearMap.toAffineMap.comp (S.reference i)
  have he (x : E d) (hx : x ∈ (N.T i).cell) :
      x - A ((N.T i).inverse x) = r (T.inverse x) := by
    have hc : T.inverse x = S.reference i ((N.T i).inverse x) :=
      (S.subdivision 1).coordinate i x hx
    change x - B (S.reference i ((N.T i).inverse x)) =
      T.forward (T.inverse x) - B (T.inverse x)
    rw [T.rightInverse (hsub hx),hc]
  refine ⟨A,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  change dist (x - A ((N.T i).inverse x)) (y - A ((N.T i).inverse y)) ≤ _
  rw [he x hx,he y hy]
  have hmean : dist (r (T.inverse x)) (r (T.inverse y)) ≤
      (η : ℝ) / L * dist (T.inverse x) (T.inverse y) := by
    rw [dist_eq_norm,dist_eq_norm]
    exact hK.norm_image_sub_le_of_norm_hasFDerivWithin_le hr hbound (hKr hy) (hKr hx)
  exact hmean.trans ((mul_le_mul_of_nonneg_left (hInv x hx y hy)
    (div_nonneg hη'.le hL.le)).trans_eq
      (by rw [← mul_assoc,div_mul_cancel₀ _ hL.ne']))

end RitzPk.Completion.Geometry.PrismProxy
