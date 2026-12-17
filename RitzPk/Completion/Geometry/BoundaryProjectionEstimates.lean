import RitzPk.Completion.Geometry.BoundaryProjection
import RitzPk.Completion.Public.PolynomialC1Secants
import RitzMain.Realization.InradiusBarycentricDerivative

/-!
# The boundary correction is a small ambient perturbation

The order-one nodal estimate uses the actual reference shape. One
application controls the affine error and two more control the
dependence on the projection and on its barycentric weight.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.BoundaryProjection
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.AffineInterpolation
open Set Metric CompatibleNodal Public PersistentFixed Filter
open Public.PolynomialHistory.NodalImage (RefShape)
open scoped Classical NNReal BigOperators Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} (M : MappedMesh Ω)

theorem nodal_dist (i : Fin M.n) {K L : ℝ}
    (hs : (∑ a, ‖coordDerivative (referenceBasis M i) a‖)*diam (M.T i).refCell ≤ K)
    (hl : 0 ≤ L) (u : Fin (d+1) → E d) (z : E d)
    (hu : ∀ a, dist (u a) z ≤ L * diam (M.T i).refCell) (x y : E d) :
    dist (nodal (referenceBasis M i) u x) (nodal (referenceBasis M i) u y) ≤
      K * L * dist x y := by
  let b := referenceBasis M i
  let v := fun a => u a - z
  have hv : nodal b u - AffineMap.const ℝ (E d) z = nodal b v := by
    apply nodal_unique
    intro a
    simp only [AffineMap.coe_sub,Pi.sub_apply,nodal_vertex,AffineMap.const_apply,v]
  have hd : ‖nodalDerivative b v‖ ≤ K*L := by
    calc
      _ ≤ _ := nodalDerivative_norm_le b v
      _ ≤ ∑ a, ‖coordDerivative b a‖*(L*diam (M.T i).refCell) := by
        apply Finset.sum_le_sum
        intro a _
        exact mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using hu a) (norm_nonneg _)
      _ = ((∑ a, ‖coordDerivative b a‖)*diam (M.T i).refCell)*L := by
        rw [← Finset.sum_mul]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hs hl
  have hxy : nodalDerivative b v (x-y) = nodal b u x - nodal b u y := by
    have e : nodalDerivative b v (x-y) = nodal b v x - nodal b v y :=
      (nodal b v).linearMap_vsub x y
    rw [e,← hv]
    simp only [AffineMap.coe_sub,Pi.sub_apply,AffineMap.const_apply,sub_sub_sub_cancel_right]
  change dist (nodal b u x) (nodal b u y) ≤ _
  rw [dist_eq_norm,dist_eq_norm,← hxy]
  exact ((nodalDerivative b v).le_opNorm _).trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))

theorem affine_error (i : Fin M.n) {K a : ℝ}
    (hs : (∑ j, ‖coordDerivative (referenceBasis M i) j‖)*diam (M.T i).refCell ≤ K)
    (ha : 0 ≤ a)
    (hd : ∀ x ∈ (M.T i).refCell, DifferentiableAt ℝ (M.T i).forward x)
    (ho : ∀ x ∈ (M.T i).refCell, ∀ y ∈ (M.T i).refCell,
      ‖fderiv ℝ (M.T i).forward x - fderiv ℝ (M.T i).forward y‖ ≤ a)
    {x y : E d} (hx : x ∈ (M.T i).refCell) (hy : y ∈ (M.T i).refCell) :
    dist (error M i x) (error M i y) ≤ (K+1)*a*dist x y := by
  let f := (M.T i).forward
  let D := fderiv ℝ f x
  let p := firstOrderAffine x (f x) D
  have hc : Convex ℝ (M.T i).refCell := by rw [M.refSimplex]; exact convex_convexHull ℝ _
  have hr (z : E d) (hz : z ∈ (M.T i).refCell) :
      dist (f z-p z) 0 ≤ a*dist z x := by
    have hder (u : E d) (hu : u ∈ (M.T i).refCell) :
        HasFDerivWithinAt (fun t => f t-p t) (fderiv ℝ f u-D) (M.T i).refCell u := by
      have hp : HasFDerivAt (fun t => p t) D u := by
        simpa only [p,firstOrderAffine_apply,map_sub] using
          ((D.hasFDerivAt (x := u)).sub_const (D x)).const_add (f x)
      exact ((hd u hu).hasFDerivAt.sub hp).hasFDerivWithinAt
    have h := hc.norm_image_sub_le_of_norm_hasFDerivWithin_le hder
      (fun t ht => ho t ht x hx) hx hz
    simpa only [p,firstOrderAffine_apply,sub_self,map_zero,add_zero,sub_zero,dist_eq_norm] using h
  let u := fun j => physicalVertex M i j - p (M.vertices i j)
  have hu (j : Fin (d+1)) : dist (u j) 0 ≤ a*diam (M.T i).refCell :=
    (hr _ (reference_vertex_mem M i j)).trans (mul_le_mul_of_nonneg_left
      (dist_le_diam_of_mem (M.T i).boundedRef (reference_vertex_mem M i j) hx) ha)
  have he : Prism.referenceSecant M i - p = nodal (referenceBasis M i) u := by
    apply nodal_unique
    intro j
    change Prism.referenceSecant M i (M.vertices i j) - p (M.vertices i j) = _
    simp only [Prism.referenceSecant_vertex,u]
  have hu' := nodal_dist M i hs ha u 0 hu x y
  rw [← he] at hu'
  change dist (Prism.referenceSecant M i x - p x) (Prism.referenceSecant M i y - p y) ≤
    K*a*dist x y at hu'
  have hx0 : f x-p x = 0 := by simp [p]
  have hy' : dist (f x - p x) (f y - p y) ≤ a*dist x y := by
    rw [hx0,dist_comm (0 : E d),dist_comm x y]
    exact hr y hy
  calc
    _ = dist ((Prism.referenceSecant M i x-p x)-(f x-p x))
        ((Prism.referenceSecant M i y-p y)-(f y-p y)) := by
          simp only [sub_sub_sub_cancel_right,error,f]
    _ ≤ dist (Prism.referenceSecant M i x-p x) (Prism.referenceSecant M i y-p y) +
        dist (f x-p x) (f y-p y) := dist_sub_sub_le _ _ _ _
    _ ≤ K*a*dist x y + a*dist x y := add_le_add hu' hy'
    _ = (K+1)*a*dist x y := by ring

theorem shift_dist (U : Set (E d)) (e : Fin M.n → E d → E d)
    (hz : ∀ i j, e i (M.vertices i j) = 0) (i : Fin M.n) {K L : ℝ}
    (hs : (∑ a, ‖coordDerivative (referenceBasis M i) a‖)*diam (M.T i).refCell ≤ K)
    (hL : 0 ≤ L)
    (he : ∀ x ∈ (M.T i).refCell, ∀ y ∈ (M.T i).refCell,
      dist (e i x) (e i y) ≤ L*dist x y)
    {x y : E d} (hx : x ∈ (M.T i).refCell) (hy : y ∈ (M.T i).refCell) :
    dist (shift M U e i x) (shift M U e i y) ≤ (1+2*K)*L*dist x y := by
  have hp (a : Fin (d+1)) {z : E d} (hz' : z ∈ (M.T i).refCell)
      (ha : a ∈ marked M U i) : project M U i a z ∈ (M.T i).refCell :=
    referenceFace_subset M i (marked M U i) (into_marked M U i ha hz')
  have hv (a : Fin (d+1)) : dist (datum M U e i x a) 0 ≤ L*diam (M.T i).refCell := by
    unfold datum
    split
    next ha =>
      have hzero := hz i a
      rw [← hzero]
      exact (he _ (hp a hx ha) _ (reference_vertex_mem M i a)).trans
        (mul_le_mul_of_nonneg_left (dist_le_diam_of_mem (M.T i).boundedRef
          (hp a hx ha) (reference_vertex_mem M i a)) hL)
    next => rw [dist_self]; exact mul_nonneg hL diam_nonneg
  have hu (a : Fin (d+1)) : ‖datum M U e i x a - datum M U e i y a‖ ≤ K*L*dist x y := by
    rw [← dist_eq_norm]
    have hg : dist (project M U i a x) (project M U i a y) ≤ K*1*dist x y := by
      unfold project
      refine nodal_dist M i hs zero_le_one
        (fun c => if c ∈ marked M U i then M.vertices i c else M.vertices i a)
        x ?_ x y
      intro c
      rw [one_mul]
      refine dist_le_diam_of_mem (M.T i).boundedRef ?_ hx
      split <;> exact reference_vertex_mem M i _
    by_cases ha : a ∈ marked M U i
    · simp only [datum,if_pos ha]
      exact (he _ (hp a hx ha) _ (hp a hy ha)).trans
        ((mul_le_mul_of_nonneg_left hg hL).trans_eq (by ring))
    · have hK : 0 ≤ K := by
        apply le_trans _ hs
        exact mul_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) diam_nonneg
      simp only [datum,if_neg ha,dist_self]
      exact mul_nonneg (mul_nonneg hK hL) dist_nonneg
  let b := referenceBasis M i
  have hy' : y ∈ convexHull ℝ (range b) := (referenceBasis_hull M i).symm.subset hy
  have hyz : dist (nodal b (datum M U e i x) y) (nodal b (datum M U e i y) y) ≤ K*L*dist x y := by
    rw [dist_eq_norm,nodal_apply,nodal_apply,← Finset.sum_sub_distrib]
    simp only [← smul_sub]
    exact nodal_norm_le b (fun a => datum M U e i x a - datum M U e i y a) hy' hu
  have hh := (dist_triangle (correction M U e i x) (nodal b (datum M U e i x) y)
    (correction M U e i y)).trans (add_le_add (nodal_dist M i hs hL _ 0 hv x y) hyz)
  calc
    dist (shift M U e i x) (shift M U e i y) ≤
        dist (e i x) (e i y) + dist (correction M U e i x) (correction M U e i y) :=
      dist_sub_sub_le _ _ _ _
    _ ≤ L*dist x y + (K*L*dist x y + K*L*dist x y) := add_le_add (he x hx y hy) hh
    _ = (1+2*K)*L*dist x y := by ring

set_option maxHeartbeats 1500000 in
theorem error_on_fine (R : FixedRealization Ω)
    (hc : ∀ i, ∀ x ∈ (R.mesh.T i).refCell, ContDiffAt ℝ 1 (R.mesh.T i).forward x)
    {κ : ℝ} (hk : 0 < κ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ S : RawSubdivision R,
      RefShape S.mesh κ → S.mesh.maxDiameter ≤ h → ∀ i, ∀ x ∈ (S.mesh.T i).refCell, ∀ y ∈ (S.mesh.T i).refCell,
        dist (error S.mesh i x) (error S.mesh i y) ≤ (((d+1 : ℕ) : ℝ)*κ+1)*a*dist x y := by
  let K := ((d+1 : ℕ) : ℝ)*κ
  let D := FixedChart.commonChartBound R
  have hD : 0 < D := FixedChart.commonChartBound_pos R
  filter_upwards [Public.PolynomialHistory.NodalImage.C1.oscillation R hc D ha] with h hosc
  intro S hs hm
  intro i x hx y hy
  have hw : (∑ j, ‖coordDerivative (referenceBasis S.mesh i) j‖)*diam (S.mesh.T i).refCell ≤ K := by
    have hir := (hs i).1
    have hshape := (hs i).2
    rw [← referenceBasis_hull S.mesh i] at hir hshape ⊢
    simpa only [Fintype.card_fin,K] using
      sum_coordDerivative_mul_diam_le_of_shape (referenceBasis S.mesh i) hir hshape
  have hd (z : E d) (hz : z ∈ (S.mesh.T i).refCell) : DifferentiableAt ℝ (S.mesh.T i).forward z := by
    rw [S.forward_eq i]
    exact (hc (S.parent i) z (S.referenceInto i hz)).differentiableAt one_ne_zero
  have ho (u : E d) (hu : u ∈ (S.mesh.T i).refCell)
      (v : E d) (hv : v ∈ (S.mesh.T i).refCell) :
      ‖fderiv ℝ (S.mesh.T i).forward u - fderiv ℝ (S.mesh.T i).forward v‖ ≤ a := by
    rw [S.forward_eq i]
    exact hosc (S.parent i) u (S.referenceInto i hu) v (S.referenceInto i hv)
      ((dist_le_diam_of_mem (S.mesh.T i).boundedRef hu hv).trans
        ((S.reference_diameter_le i).trans (mul_le_mul_of_nonneg_left hm hD.le)))
  exact affine_error S.mesh i hw ha.le hd ho hx hy

end RitzPk.Completion.Geometry.BoundaryProjection
