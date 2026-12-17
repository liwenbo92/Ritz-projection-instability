import RitzPk.Completion.Geometry.PrismProxyNodal
import RitzPk.Completion.Geometry.PrismLipCover
import RitzPk.Completion.Geometry.PieceNormalBoundaryPaths

/-!
# Secant approximation on the closed fixed proxy

For the C¹ volume charts of a surface hierarchy, the displacement on the
proxy is o(H) uniformly and its Lipschitz constant is o(1). These rates
do not assert the quadratic estimates available on smooth outer faces.
The proof works across shared faces and between disconnected components.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Filter Metric CompatibleNodal
open scoped NNReal Topology

variable {d : ℕ} {D U : TopologicalSpace.Opens (E d)}

namespace PrismProxy

/-- Agreement on identical mapped cells does not depend on a common
numbering of the vertices. Use extreme points of the whole simplex. -/
theorem same_secants (M : MappedMesh U) (N : MappedMesh D) {j : Fin M.n} {i : Fin N.n}
    (h : M.T j = N.T i) :
    EqOn (Prism.referenceSecant M j) (Prism.referenceSecant N i) (N.T i).refCell := by
  rw [N.refSimplex i]
  apply (AffineMap.eqOn_affineSpan ?_).mono (convexHull_subset_affineSpan _)
  rintro _ ⟨v,rfl⟩
  have he : N.vertices i v ∈ Set.extremePoints ℝ (convexHull ℝ (range (M.vertices j))) := by
    rw [← M.refSimplex j,h,← referenceBasis_hull N i]
    simpa only [Finset.coe_univ,image_univ] using!
      Public.AvailableHost.basis_vertex_extreme_in_face (referenceBasis N i) Finset.univ v
        (Finset.mem_univ v)
  obtain ⟨w,hw⟩ := extremePoints_convexHull_subset he
  rw [Prism.referenceSecant_vertex N i,← hw,Prism.referenceSecant_vertex M j]
  unfold physicalVertex
  rw [h,hw]

/-- Apply the closed cover estimate directly on each short-path segment. -/
theorem segment_bound (M : MappedMesh D)
    {K : ℝ≥0} (hK : ∀ i, LipschitzOnWith K (Prism.residual M) (M.T i).cell)
    (x y : E d) (hxy : segment ℝ x y ⊆ closure (D : Set (E d))) :
    dist (Prism.residual M x) (Prism.residual M y) ≤ (K : ℝ) * dist x y := by
  rw [M.cover] at hxy
  have h := Prism.lipschitzOnWith_of_convex_closed_cover
    (fun i => (M.T i).cell) (Prism.residual M) (convex_segment x y)
    (fun i => (M.T i).compactCell.isClosed) hxy hK
  exact h.dist_le_mul x (left_mem_segment ℝ x y) y (right_mem_segment ℝ x y)

end PrismProxy

namespace SurfaceP1Hierarchy
variable (Q : SurfaceP1Hierarchy D)

/-- Pass to an ambient mesh containing every original core cell. -/
theorem proxy_residual_agrees (m : ℕ) (M : MappedMesh U)
    (hf : M.FaceToFace) (hc : M.CompatibleMaps)
    (hcopy : ∀ i, ∃ j, M.T j = (Q.mesh m).T i) :
    EqOn (Prism.residual M) (Prism.residual (Q.mesh m)) (closure (D : Set (E d))) := by
  intro x hx
  rw [(Q.mesh m).cover] at hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  obtain ⟨j,hj⟩ := hcopy i
  have hxj : x ∈ (M.T j).cell := by rw [hj]; exact hi
  have hsec := PrismProxy.same_secants M (Q.mesh m) hj (((Q.mesh m).T i).mapsInverse hi)
  unfold Prism.residual
  rw [Prism.assembled_on_cell M hf hc j hxj,
    Prism.assembled_on_cell (Q.mesh m) (Q.unchanged m).faceToFace (Q.unchanged m).compatible i hi]
  unfold Prism.secant
  rw [Function.comp_apply,Function.comp_apply,hj,hsec]

/-- No regularity assumption on the frontier is used at the cell level. -/
theorem eventually_proxy_cells (hd : 0 < d) {ε : ℝ≥0} (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ i, LipschitzOnWith ε (Prism.residual (Q.mesh m))
      ((Q.mesh m).T i).cell := by
  obtain ⟨K,hK⟩ := SurfaceParent.all_pieces hd Q.initial.toFixedRealization Q.shape_pos 1
  have hK' : 0 < K + 1 := by positivity
  filter_upwards [PrismProxy.eventually_linearization Q (div_pos hε hK')] with m hm i
  obtain ⟨A,hA⟩ := hm i
  have h := PrismProxy.nodal_bound (Q.mesh m) (Q.unchanged m).faceToFace
    (Q.unchanged m).compatible i (div_pos hε hK')
    (fun f hf => hK (Q.mesh m) (Q.unchanged m) (Q.shapes m) f hf i) A hA
  rwa [div_mul_cancel₀ _ hK'.ne'] at h

/-- The assembled secant fixes every physical vertex, hence the
Lipschitz seminorm on one cell controls the displacement on that cell. -/
theorem eventually_proxy_displacement (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ x ∈ closure (D : Set (E d)),
      dist (Prism.assembled (Q.mesh m) x) x ≤ ε * heightScale m := by
  let η : ℝ≥0 := ⟨ε / Q.b,(div_pos hε Q.b_pos).le⟩
  have hη : 0 < η := div_pos hε Q.b_pos
  filter_upwards [Q.eventually_proxy_cells hd hη] with m hm x hx
  rw [(Q.mesh m).cover] at hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  let v := physicalVertex (Q.mesh m) i 0
  have hv : Prism.residual (Q.mesh m) v = 0 := by
    unfold Prism.residual v
    rw [Prism.assembly_fixes_vertex (Q.mesh m) (Q.unchanged m).faceToFace
      (Q.unchanged m).compatible,sub_self]
  have h := (hm i).dist_le_mul x hi v (physicalVertex_mem (Q.mesh m) i 0)
  rw [hv,dist_zero_right] at h
  have hsmall : dist x v ≤ Q.b * heightScale m :=
    (dist_le_diam_of_mem ((Q.mesh m).T i).compactCell.isBounded hi
      (physicalVertex_mem (Q.mesh m) i 0)).trans (Q.sizes m i).2
  rw [dist_eq_norm]
  exact h.trans ((mul_le_mul_of_nonneg_left hsmall η.coe_nonneg).trans_eq
    (by change ε / Q.b * (Q.b * heightScale m) = _
        rw [← mul_assoc,div_mul_cancel₀ _ Q.b_pos.ne']))

/-- The short paths come from a finite atlas on the fixed physical
proxy. Neither convexity nor a uniform bound on face crossings is needed. -/
theorem eventually_proxy_residual (hd : 0 < d)
    (hD : HasOneSidedLipschitzBoundary (D : Set (E d))) {ε : ℝ≥0} (hε : 0 < ε) :
    ∀ᶠ m in atTop, LipschitzOnWith ε (Prism.residual (Q.mesh m))
      (closure (D : Set (E d))) := by
  obtain ⟨R,M,hR,hgraphs⟩ := PieceNormal.exists_uniform_lipschitz_boundaryGraphs hD
    (frontier_isCompact Q.initial.mesh.bounded)
  have hcharts : HasUniformLipschitzBoundary (D : Set (E d)) R M := by
    refine ⟨hR,?_⟩
    intro z hz
    obtain ⟨G,hG,hL⟩ := hgraphs z hz
    exact ⟨G,hG,hL.lipschitzOnWith⟩
  obtain ⟨δ,A,hδ,hA,hpaths⟩ := Prism.uniform_paths (d := d) R hR M
  have hA' : 0 < A := zero_lt_one.trans_le hA
  have hε' : 0 < (ε : ℝ) := hε
  have hδ' : 0 < (δ : ℝ) := hδ
  have ht := heightScale_tendsto_zero.eventually
    (Iio_mem_nhds (half_pos (mul_pos hε' hδ')))
  filter_upwards [Q.eventually_proxy_cells hd (div_pos hε hA'),
    Q.eventually_proxy_displacement hd zero_lt_one,ht] with m hcell hdisp hm
  let N := Q.mesh m
  have hsup (x : E d) (hx : x ∈ closure (D : Set (E d))) :
      ‖Prism.residual N x‖ ≤ heightScale m := by
    simpa only [N,Prism.residual,dist_eq_norm,one_mul] using hdisp x hx
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  by_cases hxy : dist x y < (δ : ℝ)
  · have hpath := hpaths D.isOpen hcharts x hx y hy hxy
    have h := hpath.dist_image_le (Prism.residual N) (C := ε / A)
      (PrismProxy.segment_bound N hcell)
    rw [NNReal.coe_div,← mul_assoc,div_mul_cancel₀ _ (show (0:ℝ) < A from hA').ne'] at h
    exact h
  · rw [dist_eq_norm (Prism.residual N x) (Prism.residual N y)]
    apply (norm_sub_le _ _).trans
    apply (add_le_add (hsup x hx) (hsup y hy)).trans
    change heightScale m < (ε : ℝ) * (δ : ℝ) / 2 at hm
    exact le_trans (by linarith : heightScale m + heightScale m ≤ (ε : ℝ) * (δ : ℝ))
      (mul_le_mul_of_nonneg_left (le_of_not_gt hxy) hε'.le)

end SurfaceP1Hierarchy
end RitzPk.Completion.Geometry
